/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace WantedExt.Biology.UniformClockTreePriorWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped ENNReal

/-- A tip-age probability prior supported on nonnegative ages. -/
abbrev TipAgePrior :=
  {μ : ProbabilityMeasure ℝ // (μ : Measure ℝ) (Set.Ici 0) = 1}

/-- Independent age priors in original tip-label order, with extant tips fixed at zero. -/
noncomputable def tipLaw {n : ℕ} (f : Fin n → TipAgePrior)
    (extant : Finset (Fin n)) : Measure (Fin n → ℝ) :=
  Measure.pi fun i => if i ∈ extant then Measure.dirac 0 else ((f i).val : Measure ℝ)

/-- Labels in increasing age order. Stable sorting retains the original order of tied labels. -/
noncomputable def tipOrder {n : ℕ} (b : Fin n → ℝ) : List (Fin n) :=
  (List.finRange n).mergeSort fun i j => decide (b i ≤ b j)

noncomputable def sortedTips {n : ℕ} (b : Fin n → ℝ) : Fin n → ℝ :=
  fun i => b ((tipOrder b).getD i.val i)

/-- Decode ranked partitions back to the original labels after sorting tip ages. -/
noncomputable def labelledPartitions {n : ℕ} (b : Fin n → ℝ) (H : RankedHistory n) :
    List (Finset (Finset (Fin n))) := by
  classical
  exact (partitionsOf H).map fun P =>
    P.image fun B => B.image fun i => (tipOrder b).getD i.val i

/-- For sorted, nonempty tip ages this is the oldest tip age. -/
def oldestTip {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ((List.ofFn a).getLast?).getD 0

/-- Lean index `i.val` represents mathematical draw `i.val + 1`, whose lower bound
is mathematical tip `a_(i.val + 2)`, hence Lean tip index `i.val + 1`. -/
def intervalLower {n : ℕ} (a : Fin n → ℝ) (i : Fin (n - 2)) : ℝ :=
  a ⟨i.val + 1, Nat.lt_trans (Nat.lt_succ_self _) (Nat.add_lt_of_lt_sub i.isLt : i.val + 2 < n)⟩

noncomputable def rootTail {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) : ℝ :=
  ∫ u in Set.Ioi (oldestTip a), h u

/-- The root density conditioned on being older than every tip. -/
noncomputable def rootLaw {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) : Measure ℝ :=
  cond (volume.withDensity fun u => ENNReal.ofReal (h u)) (Set.Ioi (oldestTip a))

/-- The independent, unsorted uniforms, with their different lower endpoints. -/
noncomputable def drawLaw {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    Measure (Fin (n - 2) → ℝ) :=
  Measure.pi fun i => cond volume (Set.Ioo (intervalLower a i) r)

/-- Order statistics retain multiplicities. -/
noncomputable def sortInterior {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ :=
  fun i => ((List.ofFn x).mergeSort fun u v => decide (u ≤ v)).getD i.val 0

/-- Root age followed by the `n - 2` non-root merger ages. -/
abbrev AgeCoordinates (n : ℕ) := ℝ × (Fin (n - 2) → ℝ)

abbrev RankedClockTree (n : ℕ) := AgeCoordinates n × RankedHistory n

def mergerAge {n : ℕ} (c : AgeCoordinates n) (i : Fin (n - 1)) : ℝ :=
  if hi : i.val < n - 2 then c.2 ⟨i.val, hi⟩ else c.1

/-- The full partition includes as-yet unsampled singleton tips. Only blocks whose
tips are younger than the current age are present. Earlier mergers are checked separately. -/
noncomputable def presentLineages {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) (t : ℝ) : Finset (Fin (n - i.val)) := by
  classical
  exact Finset.univ.filter fun j =>
    ∀ label ∈ (blocksAfter H i.val).getD j.val ∅, a label < t

noncomputable def eligiblePairs {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (i : Fin (n - 1)) (t : ℝ) : Finset (LineagePair (n - i.val)) := by
  classical
  exact Finset.univ.filter fun p => p.val ⊆ presentLineages a H i t

/-- A uniform unordered pair of present lineages, recorded at the current rank. -/
noncomputable def mergerLaw {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (i : Fin (n - 1)) (H : RankedHistory n) : Measure (RankedHistory n) := by
  classical
  exact (Measure.uniformOfFinset (eligiblePairs a H i (mergerAge c i))).map
    fun p => Function.update H i p

/-- Visit non-root ages youngest first, then the root. Future entries of the initial
history are overwritten before use. An impossible merger has the zero measure. -/
noncomputable def joiningLaw {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n) :
    Measure (RankedHistory n) :=
  (List.finRange (n - 1)).foldl
    (fun law i => law.bind (mergerLaw a c i))
    (Measure.dirac fun i => Classical.choice (inferInstance : Nonempty (LineagePair (n - i))))

/-- Sample independent interior uniforms, sort them, then perform the uniform mergers. -/
noncomputable def fixedRootLaw {n : ℕ} (a : Fin n → ℝ) (r : ℝ) :
    Measure ((Fin (n - 2) → ℝ) × RankedHistory n) :=
  (drawLaw a r).bind fun x =>
    (joiningLaw a (r, sortInterior x)).map fun H => (sortInterior x, H)

/-- Conditional on the sorted labelled tip ages, first sample the conditioned root,
then interior draws and mergers. This construction does not use `treeDensity`. -/
noncomputable def generatedLaw {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ) :
    Measure (RankedClockTree n) :=
  (rootLaw h a).bind fun r =>
    (fixedRootLaw a r).map fun p => ((r, p.1), p.2)

/-- The joint law of the labelled tip-age vector b, drawn from `tipLaw f extant`, and the
ranked clock tree drawn from `generatedLaw h` at the sorted ages of b; b is kept unsorted, and
`labelledPartitions b` recovers the tree's partitions in the original labels. -/
noncomputable def fullPrior {n : ℕ} (f : Fin n → TipAgePrior)
    (extant : Finset (Fin n)) (h : ℝ → ℝ) :
    Measure ((Fin n → ℝ) × RankedClockTree n) :=
  (tipLaw f extant).bind fun b =>
    (generatedLaw h (sortedTips b)).map fun tree => (b, tree)

def orderedAges {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n) : Prop :=
  oldestTip a < c.1 ∧ StrictMono c.2 ∧ (∀ i, c.2 i < c.1) ∧
    ∀ i j, a j ≠ c.2 i

def compatible {n : ℕ} (a : Fin n → ℝ) (c : AgeCoordinates n)
    (H : RankedHistory n) : Prop :=
  ∀ i, H i ∈ eligiblePairs a H i (mergerAge c i)

/-- The number of interior-age draws whose interval lower endpoint is below the (ell+1)-th
interior age `t ell`. It is `s_(ell.val + 1)` in the one-based formula. -/
noncomputable def availableDraws {n : ℕ} (a : Fin n → ℝ)
    (t : Fin (n - 2) → ℝ) (ell : Fin (n - 2)) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => intervalLower a i < t ell).card

def feasibleAges {n : ℕ} (a : Fin n → ℝ) (t : Fin (n - 2) → ℝ) : Prop :=
  ∀ ell, ell.val + 1 ≤ availableDraws a t ell

noncomputable def lineageCount {n : ℕ} (a : Fin n → ℝ) (H : RankedHistory n)
    (t : Fin (n - 2) → ℝ) (ell : Fin (n - 2)) : ℕ :=
  (presentLineages a H
    ⟨ell.val, Nat.lt_of_lt_of_le ell.isLt (Nat.sub_le_sub_left (Nat.le_succ 1) n)⟩ (t ell)).card

/-- Lebesgue measure on the root and each interior age, times counting measure on
the finite set of ranked labelled histories. Invalid histories have zero density. -/
noncomputable def referenceMeasure (n : ℕ) : Measure (RankedClockTree n) :=
  ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin (n - 2) => (volume : Measure ℝ))).prod
    (Measure.count : Measure (RankedHistory n))

/-- The density of the tree prior given the tip ages `a`: at a tree with root age $r$, it is
$h(r) / \int_{a_n}^{\infty} h \cdot \prod_{i=1}^{n-2} 1/(r - a_{i+1}) \cdot
\prod_{\ell=1}^{n-2} (s_\ell - \ell + 1)/\binom{k_\ell}{2}$ (through `ENNReal.ofReal`) on
the stated support and $0$ elsewhere, with one-based indices: $a_n$ is the last entry of `a`
(`oldestTip a`), $s_\ell$ is `availableDraws` at the $\ell$-th interior age, and $k_\ell$ is
`lineageCount`, the number of lineages present at the $\ell$-th interior age.
The formula is evaluated only on strict age order, compatible labelled mergers,
and `s_ell ≥ ell`. Subtraction in the numerator is real subtraction after casting.
Elsewhere, including age ties and tip-merger coincidences, this density version is zero. -/
noncomputable def treeDensity {n : ℕ} (h : ℝ → ℝ) (a : Fin n → ℝ)
    (tree : RankedClockTree n) : ℝ≥0∞ := by
  classical
  let c := tree.1
  let H := tree.2
  exact if orderedAges a c ∧ compatible a c H ∧ feasibleAges a c.2 then
    ENNReal.ofReal (h c.1 / rootTail h a *
      (∏ i : Fin (n - 2), 1 / (c.1 - intervalLower a i)) *
      ∏ ell : Fin (n - 2),
        ((availableDraws a c.2 ell : ℝ) - (ell.val : ℝ)) /
          ((lineageCount a H c.2 ell).choose 2 : ℝ))
    else 0

/-- **Uniform clock-tree prior with dated tips.** For `n ≥ 3`, nonnegative sorted labelled
tip ages, and a measurable, nonnegative, integrable probability density `h` with positive mass
above the oldest tip, the independently constructed sampling law has density `treeDensity`
with respect to continuous ages times discrete ranked labelled histories. Equality of measures
specifies the density almost everywhere; the stated version is zero on excluded boundaries.
Compatibility includes the final two-lineage root merger and is additional to numerical support.
At Lean rank `ell.val`, the one-based rank is `ell.val + 1`, so `s_ell - ell + 1` becomes
`availableDraws - ell.val`. Tip priors are independent before label-preserving sorting; extant
tips have Dirac mass at zero. Given an all-extant root age, the interior ages are sorted iid
uniforms on `(0,r)`, independent of the uniform ranked labelled topology `randomJoining n`.

Source: F. Ronquist, S. Klopfstein, L. Vilhelmsen, S. Schulmeister, D. L. Murray and
A. P. Rasnitsyn, "A total-evidence approach to dating with fossils, applied to the early
radiation of the Hymenoptera", Systematic Biology 61(6) (2012), 973–999, Materials and Methods,
tree-prior subsection, https://doi.org/10.1093/sysbio/sys058 (PMC3478566). -/
public theorem_wanted uniformClockTreePrior_density (n : ℕ) (hn : 3 ≤ n)
    (a : Fin n → ℝ) (ha : Monotone a) (ha0 : ∀ i, 0 ≤ a i)
    (h : ℝ → ℝ) (h_meas : Measurable h) (h_nonneg : ∀ u, 0 ≤ h u)
    (h_int : Integrable h volume) (h_norm : ∫ u, h u = 1)
    (h_tail : 0 < rootTail h a) :
    (∀ (f : Fin n → TipAgePrior) (extant : Finset (Fin n)),
      iIndepFun (fun i b => b i) (tipLaw f extant) ∧
      ∀ i, HasLaw (fun b => b i)
        (if i ∈ extant then Measure.dirac 0 else ((f i).val : Measure ℝ)) (tipLaw f extant)) ∧
    (∀ b : Fin n → ℝ, (tipOrder b).Perm (List.finRange n) ∧ Monotone (sortedTips b)) ∧
    IsProbabilityMeasure (generatedLaw h a) ∧
    Measurable (treeDensity h a) ∧
    generatedLaw h a = (referenceMeasure n).withDensity (treeDensity h a) ∧
    (∀ tree : RankedClockTree n,
      (∃ ell, availableDraws a tree.1.2 ell < ell.val + 1) → treeDensity h a tree = 0) ∧
    (∀ r : ℝ, 0 < r →
      fixedRootLaw (fun _ : Fin n => 0) r =
        (Measure.map sortInterior
          (Measure.pi fun _ : Fin (n - 2) => cond volume (Set.Ioo 0 r))).prod
            (randomJoining n))

end WantedExt.Biology.UniformClockTreePriorWanted
