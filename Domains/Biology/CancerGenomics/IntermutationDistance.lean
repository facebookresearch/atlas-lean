/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Nth
public import Mathlib.Probability.Distributions.Geometric
public import MathlibExt.Probability.Process.PoissonProcessInterarrival

import Mathlib.Probability.Independence.InfinitePi
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Intermutation distance and regional hypermutation

Nik-Zainal et al. (2012) detect *kataegis*, localized clusters of somatic base substitutions,
with *rainfall plots*: the substitutions of a genome are listed in genomic order, and each one is
plotted, in that order, against the logarithm of its *intermutation distance*, the distance to
the substitution immediately before it. With the substitutions of a chromosome at positions
`p 0 < p 1 < p 2 < ⋯`, the intermutation distance of the substitution at `p (i + 1)` is

  `d i = p (i + 1) - p i`,

and the rainfall plot shows the points `(p (i + 1), log₁₀ (d i))`. Two null models of uniform
mutation along an unbounded chromosome give closely related laws for these distances.

* **Discrete (Bernoulli) model.** The bases `0, 1, 2, …` are mutated independently, each with
  probability `q ∈ (0, 1]` (`IsBernoulliSiteModel`), and `p k` is the `k`-th mutated base
  (`mutationSite`, counted from `0`). The intermutation distances are then independent, each with
  the geometric law `P(d i = x) = (1 - q)^(x - 1) q` for `x = 1, 2, …`, of mean `1 / q` and
  distribution function `P(d i ≤ x) = 1 - (1 - q)^x`.
* **Continuous (Poisson process) model.** The mutations are the points of a homogeneous Poisson
  process `N` of rate `λ > 0` per base (`ProbabilityTheory.IsPoissonProcess`), and `p k` is its
  `(k + 1)`-th point (`poissonMutationSite`). The intermutation distances are then independent
  exponential variables with mean `1 / λ`, `P(d i ≤ x) = 1 - e^{-λ x}` for `x ≥ 0`.

Recording at each base `s` whether the Poisson process has at least one point in `(s, s + 1]`
(`occupiedSite`) gives the discrete model with `q = 1 - e^{-λ}` (`occupancyProb`), not `q = λ`:
with this `q`, `1 - (1 - q)^x = 1 - e^{-λ x}` at every integer `x`, while `1 - e^{-λ} < λ` for
every `λ > 0` and `(1 - e^{-λ}) / λ → 1` as `λ → 0⁺`, so `q = λ` is only a first-order
approximation. Under either model a run of `k` consecutive distances that are each at most `x`
(`IsShortGapRun`) has probability `ρ ^ k`, with `ρ = 1 - (1 - q)^x` or `ρ = 1 - e^{-λ x}`, which
is exponentially small in `k` (for `q < 1` in the discrete model); a union bound over `n` starting
points bounds the probability that such a run occurs anywhere among them by `n ρ ^ k`.

## Main definitions

* `intermutationDistance p i`: the distance `p (i + 1) - p i` between consecutive mutations.
* `rainfallPoint p i`: the rainfall-plot point `(p (i + 1), log₁₀ (d i))`.
* `IsShortGapRun p i k x`: the `k` consecutive distances `d i, …, d (i + k - 1)` are all `≤ x`.
* `IsBernoulliSiteModel X q P`: independent mutation indicators `X s` of the bases `s`, each
  mutated with probability `q`; `mutationSite X k ω`: the `k`-th mutated base.
* `poissonMutationSite N k ω`: the `(k + 1)`-th point of a counting process `N`.
* `occupiedSite N s ω`: whether `N` has a point in `(s, s + 1]`; `occupancyProb λ = 1 - e^{-λ}`.

## Main results

* `IsBernoulliSiteModel.iIndepFun_intermutationDistance`,
  `IsBernoulliSiteModel.hasLaw_intermutationDistance`: in the discrete model the distances are
  independent and geometric on `{1, 2, …}`, with mass function
  `IsBernoulliSiteModel.measureReal_intermutationDistance_eq`, distribution function
  `IsBernoulliSiteModel.measureReal_intermutationDistance_le` and mean
  `IsBernoulliSiteModel.integral_intermutationDistance`.
* `iIndepFun_intermutationDistance_poissonMutationSite`,
  `hasLaw_intermutationDistance_poissonMutationSite`,
  `measureReal_intermutationDistance_poissonMutationSite_le`,
  `integral_intermutationDistance_poissonMutationSite`: in the continuous model they are
  independent and exponential of rate `λ`.
* `isBernoulliSiteModel_occupiedSite`: base occupancy of a Poisson process of rate `λ` is the
  discrete model with `q = 1 - e^{-λ}`; `one_sub_occupancyProb_pow` and
  `measureReal_intermutationDistance_occupiedSite_le`: its geometric distribution function equals
  the exponential one at every integer; `occupancyProb_lt` and `tendsto_one_sub_exp_neg_div`:
  `q = λ` is only first-order.
* `IsBernoulliSiteModel.measureReal_isShortGapRun`, `measureReal_isShortGapRun_poissonMutationSite`:
  the probability of a run of `k` short distances is `ρ ^ k`;
  `IsBernoulliSiteModel.tendsto_measureReal_isShortGapRun` and
  `tendsto_measureReal_isShortGapRun_poissonMutationSite`: it tends to `0` as `k → ∞`;
  `IsBernoulliSiteModel.measureReal_exists_isShortGapRun_le` and
  `measureReal_exists_isShortGapRun_poissonMutationSite_le`: the union bound `n ρ ^ k`.
* `one_le_intermutationDistance`, `intermutationDistance_eq_one_iff`: distances between distinct
  bases are at least `1`, with `d i = 1` exactly for adjacent (double) substitutions;
  `rainfallPoint_snd_sub`: rainfall heights differ by the decimal logarithm of the ratio of the
  distances.

## Implementation notes

Mutations are indexed from `0`: `p 0` is the first mutation, so `d i` is the distance written
`d_{i+2}` when positions are numbered `p_1 < p_2 < ⋯`. In the discrete model, positions are bases
`0, 1, 2, …` of a half-infinite chromosome and `mutationSite X k ω = Nat.nth (X · ω) k`; when
only finitely many bases are mutated (a null event for `q > 0`) `Nat.nth` returns its junk value
`0`. For `q = 0` no base is mutated, so the distance laws assume `q ≠ 0`; `q = 1` is allowed (every
distance is then `1`). The discrete laws are proved by computing the probability of each finite
pattern of mutated and unmutated bases and identifying the law of the sequence formed by the
first mutated base and the distances with a product of geometric laws (equality on prefix
cylinders). In the continuous model, `p k` is the hitting time of level `k + 1`, so the distances
are the interarrival times `ProbabilityTheory.PoissonProcess.interarrival N (i + 1)` after the
first point, whose law is `ProbabilityTheory.IsPoissonProcess.hasLaw_interarrival`.

## References

* S. Nik-Zainal, L. B. Alexandrov, D. C. Wedge et al., *Mutational processes molding the genomes
  of 21 breast cancers*, Cell 149 (2012), 979–993, doi:10.1016/j.cell.2012.04.024, PMC3414841,
  Results, "Regional Hypermutation, Kataegis, Is Common in Breast Cancer", and Figures 3 and S2
  (intermutation distances and rainfall plots).
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed., Wiley
  (1968), §VI.1 and §VI.8 (Bernoulli trials and their waiting times).
* J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4.
* S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
  (1975), ch. 4.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Domains.Biology.CancerGenomics.IntermutationDistance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-! ### Intermutation distances and rainfall plots -/

/-- **Intermutation distance.** For mutations listed in genomic order at positions
`p 0 < p 1 < p 2 < ⋯` of one chromosome, the intermutation distance of the mutation at `p (i + 1)`
is its distance to the mutation immediately before it,

  `d i = p (i + 1) - p i`.

With positions numbered `p_1 < p_2 < ⋯` instead, `d i` is `d_{i+2} = p_{i+2} - p_{i+1}`. On `ℕ`
the subtraction is truncated, which changes nothing for increasing positions.

Source: S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*,
Cell 149 (2012), 979–993, PMC3414841, Results, "Regional Hypermutation, Kataegis, Is Common in
Breast Cancer", and Figure 3. -/
def intermutationDistance {α : Type*} [Sub α] (p : ℕ → α) (i : ℕ) : α :=
  p (i + 1) - p i

/-- **Rainfall-plot point.** The rainfall plot of mutations at positions `p 0 < p 1 < ⋯` orders
the mutations genomically along the horizontal axis and shows the mutation at `p (i + 1)` at
height `log₁₀ (d i)`, where `d i = p (i + 1) - p i` is its intermutation distance; here the
horizontal coordinate is the position itself, so the point is `(p (i + 1), log₁₀ (d i))`. A
cluster of closely spaced mutations appears as a band below the bulk. For `d i ≤ 0`, which does
not occur for increasing positions, the height is `Real.logb 10 (d i)`, that is `log₁₀ |d i|`
for `d i < 0` and `0` for `d i = 0`.

Source: S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*,
Cell 149 (2012), 979–993, PMC3414841, Results, "Regional Hypermutation, Kataegis, Is Common in
Breast Cancer", and Figure 3. -/
noncomputable def rainfallPoint (p : ℕ → ℝ) (i : ℕ) : ℝ × ℝ :=
  (p (i + 1), Real.logb 10 (intermutationDistance p i))

/-- **Rainfall heights are decimal logarithms of distance ratios.** If two intermutation distances
`d i` (of positions `p`) and `d' j` (of positions `p'`) are positive, the heights of their
rainfall-plot points differ by `log₁₀ (d i / d' j)`: mutations `10²` bases apart in a genome
whose distances are about `10⁵` lie three decades below the bulk.

Source: S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*,
Cell 149 (2012), 979–993, PMC3414841, Figure 3. -/
theorem rainfallPoint_snd_sub (p p' : ℕ → ℝ) (i j : ℕ) (h : 0 < intermutationDistance p i)
    (h' : 0 < intermutationDistance p' j) :
    (rainfallPoint p i).2 - (rainfallPoint p' j).2 =
      Real.logb 10 (intermutationDistance p i / intermutationDistance p' j) := by
  simp only [rainfallPoint]
  rw [Real.logb_div h.ne' h'.ne']

/-- **Distinct bases are at least one base apart.** For strictly increasing positions
`p 0 < p 1 < ⋯` on `ℕ`, every intermutation distance is at least `1` bp.

Source: S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*,
Cell 149 (2012), 979–993, PMC3414841, Figure S2. -/
theorem one_le_intermutationDistance {p : ℕ → ℕ} (hp : StrictMono p) (i : ℕ) :
    1 ≤ intermutationDistance p i := by
  have := hp (Nat.lt_add_one i)
  simp only [intermutationDistance]
  omega

/-- **Distance one means a double substitution.** For strictly increasing positions on `ℕ`, the
intermutation distance `d i` equals `1` exactly when the mutations at `p i` and `p (i + 1)` are
at adjacent bases, as for a double-nucleotide substitution; such pairs show on a rainfall plot as
distances of `1` bp.

Source: S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*,
Cell 149 (2012), 979–993, PMC3414841, Figure S2. -/
theorem intermutationDistance_eq_one_iff {p : ℕ → ℕ} (hp : StrictMono p) (i : ℕ) :
    intermutationDistance p i = 1 ↔ p (i + 1) = p i + 1 := by
  have := hp (Nat.lt_add_one i)
  simp only [intermutationDistance]
  omega

/-- **Run of short intermutation distances.** `IsShortGapRun p i k x` says that the `k`
consecutive intermutation distances `d i, d (i + 1), …, d (i + k - 1)` of positions `p` are all at
most `x`: the `k + 1` mutations at `p i, …, p (i + k)` form a cluster of spacing at most `x`, the
pattern in which kataegis appears on a rainfall plot. For `k = 0` it always holds.

Source: S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*,
Cell 149 (2012), 979–993, PMC3414841, Results, "Regional Hypermutation, Kataegis, Is Common in
Breast Cancer". -/
def IsShortGapRun {α : Type*} [Sub α] [LE α] (p : ℕ → α) (i k : ℕ) (x : α) : Prop :=
  ∀ j < k, intermutationDistance p (i + j) ≤ x

/-! ### The discrete (Bernoulli) model -/

/-- **Bernoulli model of uniform mutation.** The random variables `X s : Ω → Bool` record whether
base `s = 0, 1, 2, …` of a half-infinite chromosome is mutated: they are independent under the
probability measure `P`, and each base is mutated with probability `q`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.1. -/
structure IsBernoulliSiteModel (X : ℕ → Ω → Bool) (q : unitInterval) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Each indicator is almost everywhere measurable. -/
  aemeasurable : ∀ s, AEMeasurable (X s) P
  /-- The indicators of distinct bases are independent. -/
  iIndepFun : iIndepFun X P
  /-- Each base is mutated with probability `q`. -/
  measureReal_true : ∀ s, P.real {ω | X s ω = true} = q

/-- **Mutated bases in genomic order.** `mutationSite X k ω` is the `k`-th base `s` (counted from
`0`) with `X s ω = true`, so that `mutationSite X 0 ω < mutationSite X 1 ω < ⋯` are the mutated
bases in order when infinitely many bases are mutated; otherwise `Nat.nth` returns `0` past the
last one.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8; S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast
cancers*, Cell 149 (2012), 979–993, PMC3414841, Figure 3. -/
noncomputable def mutationSite (X : ℕ → Ω → Bool) (k : ℕ) (ω : Ω) : ℕ :=
  Nat.nth (fun s => X s ω = true) k

namespace IsBernoulliSiteModel

variable {X : ℕ → Ω → Bool} {q : unitInterval}

-- The probability of a value of one indicator.
private noncomputable def wt (q : ℝ) (b : Bool) : ℝ :=
  if b then q else 1 - q

private lemma wt_nonneg (q : unitInterval) (b : Bool) : 0 ≤ wt q b := by
  cases b <;> simp [wt, q.2.1, q.2.2]

private lemma measure_eq (hX : IsBernoulliSiteModel X q P) (s : ℕ) (b : Bool) :
    P {ω | X s ω = b} = ENNReal.ofReal (wt q b) := by
  have := hX.isProbabilityMeasure
  have htrue : P {ω | X s ω = true} = ENNReal.ofReal q := by
    rw [← hX.measureReal_true s, ofReal_measureReal]
  cases b with
  | true => simpa [wt] using htrue
  | false =>
    have hnull : NullMeasurableSet {ω | X s ω = true} P :=
      (hX.aemeasurable s).nullMeasurableSet_preimage (measurableSet_singleton true)
    have hc : {ω | X s ω = false} = {ω | X s ω = true}ᶜ := by
      ext ω
      simp
    rw [hc, prob_compl_eq_one_sub₀ hnull, htrue]
    simp only [wt, Bool.false_eq_true, ↓reduceIte]
    rw [ENNReal.ofReal_sub _ q.2.1, ENNReal.ofReal_one]

-- The probability of a pattern of mutated and unmutated bases among `0, …, n - 1`.
private lemma measure_pattern (hX : IsBernoulliSiteModel X q P) (n : ℕ) (b : ℕ → Bool) :
    P {ω | ∀ s < n, X s ω = b s} = ENNReal.ofReal (∏ s ∈ Finset.range n, wt q (b s)) := by
  have hset : {ω | ∀ s < n, X s ω = b s} = ⋂ s ∈ Finset.range n, X s ⁻¹' {b s} := by
    ext ω
    simp
  rw [hset, hX.iIndepFun.measure_inter_preimage_eq_mul _ (fun _ _ => measurableSet_singleton _),
    ENNReal.ofReal_prod_of_nonneg (fun s _ => wt_nonneg q (b s))]
  exact Finset.prod_congr rfl fun s _ => hX.measure_eq s (b s)

-- For `q > 0`, infinitely many bases are mutated almost surely.
private lemma ae_infinite (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) :
    ∀ᵐ ω ∂P, {s | X s ω = true}.Infinite := by
  have hq0 : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 fun h => hq (Subtype.ext h.symm)
  have hnull : ∀ n, P {ω | ∀ s, n ≤ s → X s ω = false} = 0 := by
    intro n
    have hle : ∀ L : ℕ, P {ω | ∀ s, n ≤ s → X s ω = false} ≤ ENNReal.ofReal (1 - q) ^ L := by
      intro L
      calc P {ω | ∀ s, n ≤ s → X s ω = false}
          ≤ P (⋂ s ∈ Finset.Ico n (n + L), X s ⁻¹' {false}) := by
            refine measure_mono fun ω hω => ?_
            simp only [mem_iInter, mem_preimage, mem_singleton_iff, Finset.mem_Ico]
            exact fun s hs => hω s hs.1
        _ = ∏ s ∈ Finset.Ico n (n + L), P (X s ⁻¹' {false}) :=
            hX.iIndepFun.measure_inter_preimage_eq_mul _ fun _ _ => measurableSet_singleton _
        _ = ENNReal.ofReal (1 - q) ^ L := by
            have hf : ∀ s, P (X s ⁻¹' {false}) = ENNReal.ofReal (wt q false) := fun s =>
              hX.measure_eq s false
            rw [Finset.prod_congr rfl fun s _ => hf s]
            simp [wt]
    have hlt : ENNReal.ofReal (1 - (q : ℝ)) < 1 := ENNReal.ofReal_lt_one.2 (by linarith)
    exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
      zero_le
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null hnull)
  simp only [mem_ofPred_eq, Set.not_infinite] at hω
  obtain ⟨n, hn⟩ := hω.bddAbove
  refine mem_iUnion.2 ⟨n + 1, fun s hs => ?_⟩
  by_contra h
  have := hn (show s ∈ {s | X s ω = true} by simpa using h)
  omega

private lemma count_eq_zero_of_forall {p : ℕ → Prop} [DecidablePred p] {n : ℕ}
    (h : ∀ s < n, ¬ p s) : Nat.count p n = 0 := by
  rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun s hs => h s (Finset.mem_range.1 hs)

-- `Nat.nth` described through `Nat.count`, also when the predicate holds only finitely often.
private lemma nth_eq_iff (p : ℕ → Prop) [DecidablePred p] (i a : ℕ) :
    Nat.nth p i = a ↔ (p a ∧ Nat.count p a = i) ∨ (a = 0 ∧ ∀ k, Nat.count p k ≤ i) := by
  by_cases hn : ∀ hf : (Set.ofPred p).Finite, i < hf.toFinset.card
  · have hmem := Nat.nth_mem i hn
    have hcount := Nat.count_nth hn
    constructor
    · rintro rfl
      exact Or.inl ⟨hmem, hcount⟩
    · rintro (⟨hpa, hca⟩ | ⟨rfl, hle⟩)
      · rw [← hca, Nat.nth_count hpa]
      · exfalso
        have := hle (Nat.nth p i + 1)
        rw [Nat.count_succ, hcount] at this
        simp [hmem] at this
  · simp only [not_forall, not_lt] at hn
    obtain ⟨hf, hcard⟩ := hn
    have h0 : Nat.nth p i = 0 := Nat.nth_of_card_le hf hcard
    have hle : ∀ k, Nat.count p k ≤ i := fun k => (Nat.count_le_card hf k).trans hcard
    constructor
    · intro h
      exact Or.inr ⟨h ▸ h0, hle⟩
    · rintro (⟨hpa, hca⟩ | ⟨rfl, -⟩)
      · exfalso
        have := (Nat.count_le_card hf (a + 1)).trans hcard
        rw [Nat.count_succ, hca] at this
        simp [hpa] at this
      · exact h0

private lemma measurable_count (hXm : ∀ s, Measurable (X s)) (n : ℕ) :
    Measurable fun ω => Nat.count (fun s => X s ω = true) n := by
  induction n with
  | zero =>
    simp only [Nat.count_zero]
    exact measurable_const
  | succ n ih =>
    simp only [Nat.count_succ]
    exact ih.add (Measurable.ite (hXm n (measurableSet_singleton true)) measurable_const
      measurable_const)

private lemma measurable_mutationSite (hXm : ∀ s, Measurable (X s)) (k : ℕ) :
    Measurable (mutationSite X k) := by
  refine measurable_to_countable' fun a => ?_
  have h : mutationSite X k ⁻¹' {a} =
      ({ω | X a ω = true} ∩ (fun ω => Nat.count (fun s => X s ω = true) a) ⁻¹' {k}) ∪
        ({_ω | a = 0} ∩ ⋂ n, (fun ω => Nat.count (fun s => X s ω = true) n) ⁻¹' Iic k) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mutationSite, nth_eq_iff, mem_union,
      mem_inter_iff, mem_ofPred_eq, mem_iInter, mem_Iic]
  rw [h]
  exact ((hXm a (measurableSet_singleton _)).inter
    (measurable_count hXm a (measurableSet_singleton k))).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun n =>
      measurable_count hXm n measurableSet_Iic))

-- The first mutated base followed by the intermutation distances.
private noncomputable def siteSeq (X : ℕ → Ω → Bool) (ω : Ω) : ℕ → ℕ
  | 0 => mutationSite X 0 ω
  | i + 1 => intermutationDistance (fun k => mutationSite X k ω) i

-- Their laws: geometric on `ℕ`, then geometric on `{1, 2, …}`.
private noncomputable def siteLaw (q : unitInterval) : ℕ → Measure ℕ
  | 0 => geometricMeasure q
  | _ + 1 => (geometricMeasure q).map Nat.succ

private lemma isProbabilityMeasure_siteLaw (q : unitInterval) (i : ℕ) :
    IsProbabilityMeasure (siteLaw q i) := by
  cases i with
  | zero => exact isProbabilityMeasure_geometricMeasure
  | succ i =>
    change IsProbabilityMeasure ((geometricMeasure q).map Nat.succ)
    infer_instance

-- The geometric mass function terms of a pattern with gaps `x`.
private noncomputable def geomTerm (q : ℝ) (x : ℕ → ℕ) : ℕ → ℝ
  | 0 => (1 - q) ^ x 0 * q
  | i + 1 => (1 - q) ^ (x (i + 1) - 1) * q

private lemma geomTerm_nonneg (q : unitInterval) (x : ℕ → ℕ) (i : ℕ) : 0 ≤ geomTerm q x i := by
  have h1 : 0 ≤ 1 - (q : ℝ) := by linarith [q.2.2]
  cases i <;> simp only [geomTerm] <;> exact mul_nonneg (pow_nonneg h1 _) q.2.1

private lemma map_succ_singleton (q : unitInterval) (hq : q ≠ 0) {v : ℕ} (hv : 1 ≤ v) :
    (geometricMeasure q).map Nat.succ {v} = ENNReal.ofReal ((1 - q) ^ (v - 1) * q) := by
  rw [Measure.map_apply measurable_from_nat (measurableSet_singleton v)]
  have : Nat.succ ⁻¹' {v} = {v - 1} := by
    ext n
    simp only [mem_preimage, mem_singleton_iff]
    omega
  rw [this, geometricMeasure_singleton hq]

private lemma map_succ_singleton_zero (q : unitInterval) :
    (geometricMeasure q).map Nat.succ {0} = 0 := by
  rw [Measure.map_apply measurable_from_nat (measurableSet_singleton 0)]
  have : Nat.succ ⁻¹' {0} = ∅ := by
    ext n
    simp
  rw [this, measure_empty]

private lemma siteLaw_singleton (hq : q ≠ 0) (x : ℕ → ℕ) (hx : ∀ j, 1 ≤ x (j + 1)) (i : ℕ) :
    siteLaw q i {x i} = ENNReal.ofReal (geomTerm q x i) := by
  cases i with
  | zero => exact geometricMeasure_singleton hq _
  | succ i => exact map_succ_singleton q hq (hx i)

-- Partial sums of the gaps: the positions of a pattern.
private def psum (x : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (j + 1), x i

private lemma psum_zero (x : ℕ → ℕ) : psum x 0 = x 0 := by
  simp [psum]

private lemma psum_succ (x : ℕ → ℕ) (j : ℕ) : psum x (j + 1) = psum x j + x (j + 1) := by
  simp only [psum]
  rw [Finset.sum_range_succ _ (j + 1)]

private lemma psum_strictMono {x : ℕ → ℕ} (hx : ∀ j, 1 ≤ x (j + 1)) : StrictMono (psum x) :=
  strictMono_nat_of_lt_succ fun j => by
    rw [psum_succ]
    have := hx j
    omega

private lemma not_mem_range_of_lt_lt {a : ℕ → ℕ} (ha : StrictMono a) {K c : ℕ}
    (h1 : a K < c) (h2 : c < a (K + 1)) : c ∉ Set.range a := by
  rintro ⟨j, rfl⟩
  have := ha.lt_iff_lt.1 h1
  have := ha.lt_iff_lt.1 h2
  omega

private lemma not_mem_range_of_lt {a : ℕ → ℕ} (ha : StrictMono a) {c : ℕ} (h : c < a 0) :
    c ∉ Set.range a := by
  rintro ⟨j, rfl⟩
  have := ha.monotone (Nat.zero_le j)
  omega

-- The probability of the pattern with mutated bases exactly at the partial sums of `x`.
private lemma prod_wt_pattern (q : ℝ) (x : ℕ → ℕ) (hx : ∀ j, 1 ≤ x (j + 1)) (b : ℕ → Bool)
    (hb : ∀ s, b s = true ↔ s ∈ Set.range (psum x)) (K : ℕ) :
    ∏ s ∈ Finset.range (psum x K + 1), wt q (b s) =
      ∏ i ∈ Finset.range (K + 1), geomTerm q x i := by
  have ha := psum_strictMono hx
  have hfalse : ∀ s, s ∉ Set.range (psum x) → b s = false := fun s hs => by
    cases h : b s
    · rfl
    · exact absurd ((hb s).1 h) hs
  have htrue : ∀ j, b (psum x j) = true := fun j => (hb _).2 ⟨j, rfl⟩
  induction K with
  | zero =>
    rw [Finset.prod_range_succ, psum_zero, Finset.prod_range_one]
    rw [Finset.prod_congr rfl fun s hs => by
      rw [hfalse s (not_mem_range_of_lt ha (by rw [psum_zero]; exact Finset.mem_range.1 hs))]]
    have h0 := htrue 0
    rw [psum_zero] at h0
    simp [wt, h0, geomTerm]
  | succ K ih =>
    have hle : psum x K + 1 ≤ psum x (K + 1) + 1 := by
      have := ha (Nat.lt_add_one K)
      omega
    rw [← Finset.prod_range_mul_prod_Ico _ hle, ih, Finset.prod_range_succ _ (K + 1),
      Finset.prod_Ico_eq_prod_range]
    congr 1
    obtain ⟨y, hy⟩ : ∃ y, x (K + 1) = y + 1 := ⟨x (K + 1) - 1, by have := hx K; omega⟩
    have hlen : psum x (K + 1) + 1 - (psum x K + 1) = y + 1 := by
      rw [psum_succ]
      omega
    rw [hlen, Finset.prod_range_succ]
    have hlast : psum x K + 1 + y = psum x (K + 1) := by
      rw [psum_succ]
      omega
    rw [hlast, htrue, Finset.prod_congr rfl fun t ht => by
      rw [hfalse _ (not_mem_range_of_lt_lt ha (K := K) (by omega)
        (by rw [psum_succ]; have := Finset.mem_range.1 ht; omega))]]
    simp [wt, geomTerm, hy]

-- On an infinite set, consecutive `Nat.nth` values at given positions mean a pattern.
private lemma nth_eq_iff_pattern {p : ℕ → Prop} (hp : (Set.ofPred p).Infinite)
    {a : ℕ → ℕ} (ha : StrictMono a) (K : ℕ) :
    (∀ j ≤ K, Nat.nth p j = a j) ↔ ∀ s ≤ a K, (p s ↔ s ∈ Set.range a) := by
  classical
  constructor
  · intro h s hs
    constructor
    · intro hps
      have hc : Nat.nth p (Nat.count p s) = s := Nat.nth_count hps
      by_cases hcK : Nat.count p s ≤ K
      · exact ⟨Nat.count p s, (h _ hcK).symm.trans hc⟩
      · exfalso
        have := Nat.nth_strictMono hp (show K < Nat.count p s by omega)
        rw [hc, h K le_rfl] at this
        omega
    · rintro ⟨j, rfl⟩
      by_cases hj : j ≤ K
      · rw [← h j hj]
        exact Nat.nth_mem_of_infinite hp j
      · exfalso
        have := ha (show K < j by omega)
        omega
  · intro h
    have hpa : ∀ j ≤ K, p (a j) := fun j hj => (h (a j) (ha.monotone hj)).2 ⟨j, rfl⟩
    have hcount : ∀ j ≤ K, Nat.count p (a j) = j := by
      intro j
      induction j with
      | zero =>
        intro hK
        refine count_eq_zero_of_forall fun s hs hps => ?_
        exact not_mem_range_of_lt ha hs ((h s (by have := ha.monotone hK; omega)).1 hps)
      | succ j ih =>
        intro hj
        have hlt := ha (Nat.lt_add_one j)
        obtain ⟨d, hd⟩ : ∃ d, a (j + 1) = a j + 1 + d := ⟨a (j + 1) - a j - 1, by omega⟩
        rw [hd, Nat.count_add, Nat.count_succ, ih (by omega)]
        have hzero : Nat.count (fun t => p (a j + 1 + t)) d = 0 := by
          refine count_eq_zero_of_forall fun t ht hpt => ?_
          have hle : a j + 1 + t ≤ a K := by
            have := ha.monotone hj
            omega
          exact not_mem_range_of_lt_lt ha (K := j) (by omega) (by omega) ((h _ hle).1 hpt)
        simp [hpa j (by omega), hzero]
    intro j hj
    have := Nat.nth_count (hpa j hj)
    rwa [hcount j hj] at this

private lemma siteSeq_eq_iff {ω : Ω} (hω : {s | X s ω = true}.Infinite) (x : ℕ → ℕ) (K : ℕ) :
    (∀ i < K + 1, siteSeq X ω i = x i) ↔ ∀ j ≤ K, mutationSite X j ω = psum x j := by
  have hm : StrictMono fun k => mutationSite X k ω := Nat.nth_strictMono hω
  constructor
  · intro h j
    induction j with
    | zero =>
      intro _
      rw [psum_zero, ← h 0 (Nat.succ_pos K)]
      rfl
    | succ j ih =>
      intro hj
      have hgap : mutationSite X (j + 1) ω - mutationSite X j ω = x (j + 1) := h (j + 1) (by omega)
      have := hm (Nat.lt_add_one j)
      rw [psum_succ, ← ih (by omega)]
      simp only at this
      omega
  · intro h i hi
    cases i with
    | zero =>
      simp only [siteSeq]
      rw [h 0 (Nat.zero_le K), psum_zero]
    | succ i =>
      simp only [siteSeq, intermutationDistance]
      rw [h (i + 1) (by omega), h i (by omega), psum_succ]
      omega

private lemma bool_eq_iff (c : Bool) (Q : Prop) [Decidable Q] :
    c = decide Q ↔ (c = true ↔ Q) := by
  cases c <;> by_cases hQ : Q <;> simp [hQ]

-- The probability of a prefix of values of the first mutated base and the distances.
private lemma measure_siteSeq_prefix (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) (k : ℕ)
    (v : ℕ → ℕ) :
    P {ω | ∀ i < k, siteSeq X ω i = v i} = ∏ i ∈ Finset.range k, siteLaw q i {v i} := by
  have := hX.isProbabilityMeasure
  cases k with
  | zero => simp
  | succ K =>
  by_cases hA : ∃ j < K, v (j + 1) = 0
  · obtain ⟨j, hj, hv⟩ := hA
    rw [Finset.prod_eq_zero (i := j + 1) (Finset.mem_range.2 (by omega))
      (by simp only [siteLaw]; rw [hv, map_succ_singleton_zero])]
    refine measure_mono_null (t := {ω | siteSeq X ω (j + 1) = 0})
      (fun ω hω => (hω (j + 1) (by omega)).trans hv) ?_
    have hae : ∀ᵐ ω ∂P, ¬ siteSeq X ω (j + 1) = 0 := by
      filter_upwards [hX.ae_infinite hq] with ω hω
      simp only [siteSeq]
      exact Nat.one_le_iff_ne_zero.1 (one_le_intermutationDistance (Nat.nth_strictMono hω) j)
    simpa using ae_iff.1 hae
  · simp only [not_exists, not_and] at hA
    classical
    set x : ℕ → ℕ := fun j => if j ≤ K then v j else 1 with hxdef
    have hx : ∀ j, 1 ≤ x (j + 1) := fun j => by
      simp only [hxdef]
      split_ifs with h
      · exact Nat.one_le_iff_ne_zero.2 (hA j (by omega))
      · exact le_rfl
    have hvx : ∀ i < K + 1, v i = x i := fun i hi => by simp [hxdef, Nat.lt_succ_iff.1 hi]
    have ha := psum_strictMono hx
    set b : ℕ → Bool := fun s => decide (s ∈ Set.range (psum x)) with hbdef
    have hb : ∀ s, b s = true ↔ s ∈ Set.range (psum x) := fun s => by simp [hbdef]
    have hcongr : {ω | ∀ i < K + 1, siteSeq X ω i = v i} =ᵐ[P]
        {ω | ∀ s < psum x K + 1, X s ω = b s} := by
      filter_upwards [hX.ae_infinite hq] with ω hω
      have h1 : (∀ i < K + 1, siteSeq X ω i = v i) ↔ ∀ i < K + 1, siteSeq X ω i = x i :=
        forall₂_congr fun i hi => by rw [hvx i hi]
      rw [h1, siteSeq_eq_iff hω x K]
      exact (nth_eq_iff_pattern hω ha K).trans (forall_congr' fun s => by
        rw [Nat.lt_succ_iff, hbdef]
        exact imp_congr_right fun _ => (bool_eq_iff _ _).symm)
    rw [measure_congr hcongr, hX.measure_pattern, prod_wt_pattern q x hx b hb K,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => geomTerm_nonneg q x i)]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hvx i (Finset.mem_range.1 hi), siteLaw_singleton hq x hx i]

-- Two finite measures on `ℕ → ℕ` that agree on every prefix cylinder are equal.
private lemma measure_eq_of_prefix {ν ν' : Measure (ℕ → ℕ)} [IsFiniteMeasure ν]
    [IsFiniteMeasure ν']
    (h : ∀ k (v : ℕ → ℕ), ν {y | ∀ i < k, y i = v i} = ν' {y | ∀ i < k, y i = v i}) :
    ν = ν' := by
  have hk : ∀ k, ν.map (Finset.range k).restrict = ν'.map (Finset.range k).restrict := by
    intro k
    refine Measure.ext_of_singleton fun u => ?_
    rw [Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℕ => ℕ) _)
        (measurableSet_singleton u),
      Measure.map_apply (Finset.measurable_restrict (X := fun _ : ℕ => ℕ) _)
        (measurableSet_singleton u)]
    set v : ℕ → ℕ := fun i => if hi : i < k then u ⟨i, Finset.mem_range.2 hi⟩ else 0 with hv
    have hset : (Finset.range k).restrict (π := fun _ : ℕ => ℕ) ⁻¹' {u} =
        {y : ℕ → ℕ | ∀ i < k, y i = v i} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq]
      constructor
      · rintro rfl i hi
        simp [hv, hi]
      · intro hy
        funext ⟨i, hi⟩
        have := hy i (Finset.mem_range.1 hi)
        simpa [hv, Finset.mem_range.1 hi] using this
    rw [hset, h]
  refine IsProjectiveLimit.unique (P := fun I => ν'.map I.restrict) (fun I => ?_) (fun I => rfl)
  obtain ⟨k, hI⟩ : ∃ k, I ⊆ Finset.range k :=
    ⟨I.sup id + 1, fun i hi => Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  change ν.map I.restrict = ν'.map I.restrict
  rw [← Finset.restrict₂_comp_restrict hI,
    ← Measure.map_map (Finset.measurable_restrict₂ hI) (Finset.measurable_restrict _),
    ← Measure.map_map (Finset.measurable_restrict₂ hI) (Finset.measurable_restrict _), hk k]

private lemma aemeasurable_siteSeq (hX : IsBernoulliSiteModel X q P) :
    AEMeasurable (fun ω => siteSeq X ω) P := by
  set X' : ℕ → Ω → Bool := fun s => (hX.aemeasurable s).mk (X s) with hX'
  have hXm : ∀ s, Measurable (X' s) := fun s => (hX.aemeasurable s).measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ s, X s ω = X' s ω :=
    ae_all_iff.2 fun s => (hX.aemeasurable s).ae_eq_mk
  have hmeas : Measurable fun ω => siteSeq X' ω := by
    refine measurable_pi_iff.2 fun i => ?_
    cases i with
    | zero => exact measurable_mutationSite hXm 0
    | succ i =>
      exact (measurable_mutationSite hXm (i + 1)).sub (measurable_mutationSite hXm i)
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [hae] with ω hω
  have hp : (fun s => X' s ω = true) = fun s => X s ω = true := by
    funext s
    rw [hω s]
  funext i
  cases i <;> simp only [siteSeq, intermutationDistance, mutationSite, hp]

-- The first mutated base and the distances are independent with geometric laws.
private lemma hasLaw_siteSeq (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) :
    HasLaw (fun ω => siteSeq X ω) (Measure.infinitePi (siteLaw q)) P := by
  have := hX.isProbabilityMeasure
  have := isProbabilityMeasure_siteLaw q
  refine ⟨hX.aemeasurable_siteSeq, measure_eq_of_prefix fun k v => ?_⟩
  have hpi : {y : ℕ → ℕ | ∀ i < k, y i = v i} = (↑(Finset.range k) : Set ℕ).pi fun i => {v i} := by
    ext y
    simp
  rw [hpi, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _),
    Measure.map_apply_of_aemeasurable hX.aemeasurable_siteSeq
      (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => measurableSet_singleton _),
    ← measure_siteSeq_prefix hX hq k v]
  congr 1
  ext ω
  simp

private lemma iIndepFun_siteSeq (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) :
    ProbabilityTheory.iIndepFun (fun i ω => siteSeq X ω i) P ∧
      ∀ i, HasLaw (fun ω => siteSeq X ω i) (siteLaw q i) P := by
  have := hX.isProbabilityMeasure
  have := isProbabilityMeasure_siteLaw q
  have hZ := hX.hasLaw_siteSeq hq
  have hmarg : ∀ i, HasLaw (fun ω => siteSeq X ω i) (siteLaw q i) P := fun i =>
    (show HasLaw (fun y : ℕ → ℕ => y i) (siteLaw q i) (Measure.infinitePi (siteLaw q)) from
      ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩).comp hZ
  refine ⟨?_, hmarg⟩
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀ hZ.aemeasurable]
  change P.map (fun ω => siteSeq X ω) = _
  rw [hZ.map_eq]
  congr 1
  funext i
  exact (hmarg i).map_eq.symm

/-- **Independent intermutation distances in the Bernoulli model.** If the bases `0, 1, 2, …` are
mutated independently with probability `q ≠ 0`, the intermutation distances
`d j = mutationSite X (j + 1) - mutationSite X j` of the mutated bases are independent.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem iIndepFun_intermutationDistance (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) :
    ProbabilityTheory.iIndepFun (fun j ω => intermutationDistance (mutationSite X · ω) j) P :=
  (hX.iIndepFun_siteSeq hq).1.precomp (g := Nat.succ) Nat.succ_injective

/-- **Geometric intermutation distances in the Bernoulli model.** If the bases `0, 1, 2, …` are
mutated independently with probability `q ≠ 0`, each intermutation distance
`d j = mutationSite X (j + 1) - mutationSite X j` has the geometric law on `{1, 2, …}`: the image
of `geometricMeasure q` (the law of the number of failures before the first success) under
`n ↦ n + 1`, so that `P(d j = x) = (1 - q)^(x - 1) q` for `x ≥ 1`
(`IsBernoulliSiteModel.measureReal_intermutationDistance_eq`).

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem hasLaw_intermutationDistance (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) (j : ℕ) :
    HasLaw (fun ω => intermutationDistance (mutationSite X · ω) j)
      ((geometricMeasure q).map Nat.succ) P :=
  (hX.iIndepFun_siteSeq hq).2 (j + 1)

/-- **Mass function of an intermutation distance in the Bernoulli model.** If the bases are
mutated independently with probability `q ≠ 0`, each intermutation distance takes the value
`x ≥ 1` with probability `(1 - q)^(x - 1) q`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem measureReal_intermutationDistance_eq (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0)
    (j : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    P.real {ω | intermutationDistance (mutationSite X · ω) j = x} = (1 - q) ^ (x - 1) * q := by
  rw [measureReal_def, (hX.hasLaw_intermutationDistance hq j).measure_eq
    (p := fun n => n = x) (measurableSet_singleton x)]
  change ((geometricMeasure q).map Nat.succ {x}).toReal = _
  rw [map_succ_singleton q hq hx, ENNReal.toReal_ofReal
    (mul_nonneg (pow_nonneg (by linarith [q.2.2]) _) q.2.1)]

private lemma measure_le (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) (j x : ℕ) :
    P {ω | intermutationDistance (mutationSite X · ω) j ≤ x} =
      ENNReal.ofReal (1 - (1 - q) ^ x) := by
  rw [(hX.hasLaw_intermutationDistance hq j).measure_eq (p := fun n => n ≤ x) measurableSet_Iic]
  rw [Measure.map_apply measurable_from_nat (s := {n : ℕ | n ≤ x}) measurableSet_Iic]
  have hset : Nat.succ ⁻¹' {n | n ≤ x} = ↑(Finset.range x) := by
    ext n
    simp only [mem_preimage, mem_ofPred_eq, Finset.coe_range, mem_Iio]
    omega
  have h1 : 0 ≤ 1 - (q : ℝ) := by linarith [q.2.2]
  rw [hset, ← sum_measure_singleton]
  rw [Finset.sum_congr rfl fun n _ => geometricMeasure_singleton hq n,
    ← ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (pow_nonneg h1 _) q.2.1),
    ← Finset.sum_mul]
  congr 1
  have := mul_neg_geom_sum (1 - (q : ℝ)) x
  rw [sub_sub_cancel] at this
  rw [mul_comm, this]

/-- **Distribution function of an intermutation distance in the Bernoulli model.** If the bases
are mutated independently with probability `q ≠ 0`, each intermutation distance is at most
`x ∈ ℕ` with probability `1 - (1 - q)^x`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem measureReal_intermutationDistance_le (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0)
    (j x : ℕ) :
    P.real {ω | intermutationDistance (mutationSite X · ω) j ≤ x} = 1 - (1 - q) ^ x := by
  rw [measureReal_def, hX.measure_le hq j x, ENNReal.toReal_ofReal]
  have h1 : 0 ≤ 1 - (q : ℝ) := by linarith [q.2.2]
  have h2 : (1 - (q : ℝ)) ^ x ≤ 1 := pow_le_one₀ h1 (by linarith [q.2.1])
  linarith

/-- **Mean intermutation distance in the Bernoulli model.** If the bases are mutated independently
with probability `q ≠ 0`, each intermutation distance has mean `1 / q`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem integral_intermutationDistance (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) (j : ℕ) :
    ∫ ω, ((intermutationDistance (mutationSite X · ω) j : ℕ) : ℝ) ∂P = (q : ℝ)⁻¹ := by
  have hlaw := hX.hasLaw_intermutationDistance hq j
  have hq0 : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 fun h => hq (Subtype.ext h.symm)
  have hr0 : 0 ≤ 1 - (q : ℝ) := by linarith [q.2.2]
  have hr1 : 1 - (q : ℝ) < 1 := by linarith
  have hn : ‖1 - (q : ℝ)‖ < 1 := by
    rw [Real.norm_of_nonneg hr0]
    exact hr1
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  simp only [pow_one] at h1
  have h2 := summable_geometric_of_lt_one hr0 hr1
  have e : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((1 - (q : ℝ)) ^ n * q)) =
      fun n : ℕ => ((n : ℝ) * (1 - (q : ℝ)) ^ n + (1 - (q : ℝ)) ^ n) * q := by
    funext n
    push_cast
    ring
  have hsum : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((1 - (q : ℝ)) ^ n * q) := by
    rw [e]
    exact (h1.add h2).mul_right _
  have hval : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ((1 - (q : ℝ)) ^ n * q) = (q : ℝ)⁻¹ := by
    rw [e, tsum_mul_right, h1.tsum_add h2, tsum_coe_mul_geometric_of_norm_lt_one hn,
      tsum_geometric_of_lt_one hr0 hr1, sub_sub_cancel]
    field_simp
    ring
  have hlint : ∫⁻ ω, ENNReal.ofReal ((intermutationDistance (mutationSite X · ω) j : ℕ) : ℝ) ∂P =
      ENNReal.ofReal (q : ℝ)⁻¹ := by
    calc ∫⁻ ω, ENNReal.ofReal ((intermutationDistance (mutationSite X · ω) j : ℕ) : ℝ) ∂P
        = ∫⁻ n, ENNReal.ofReal (n : ℝ) ∂((geometricMeasure q).map Nat.succ) :=
          hlaw.lintegral_comp (f := fun n : ℕ => ENNReal.ofReal (n : ℝ))
            measurable_from_nat.aemeasurable
      _ = ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℕ) : ℝ) * geometricMeasure q {n} := by
          rw [lintegral_map measurable_from_nat measurable_from_nat, lintegral_countable']
      _ = ENNReal.ofReal (q : ℝ)⁻¹ := by
          rw [← hval, ENNReal.ofReal_tsum_of_nonneg
            (fun n => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hr0 _) q.2.1)) hsum]
          refine tsum_congr fun n => ?_
          rw [geometricMeasure_singleton hq, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => Nat.cast_nonneg _)
    (measurable_from_nat.comp_aemeasurable hlaw.aemeasurable).aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (inv_nonneg.2 hq0.le)]

/-- **Probability of a run of short distances in the Bernoulli model.** If the bases are mutated
independently with probability `q ≠ 0`, the `k` consecutive intermutation distances
`d i, …, d (i + k - 1)` are all at most `x ∈ ℕ` with probability `(1 - (1 - q)^x)^k`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem measureReal_isShortGapRun (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0) (i k x : ℕ) :
    P.real {ω | IsShortGapRun (mutationSite X · ω) i k x} = (1 - (1 - q) ^ x) ^ k := by
  have hind := (hX.iIndepFun_intermutationDistance hq).precomp (g := fun j => i + j)
    (add_right_injective i)
  have hset : {ω | IsShortGapRun (mutationSite X · ω) i k x} =
      ⋂ j ∈ Finset.range k,
        (fun ω => intermutationDistance (mutationSite X · ω) (i + j)) ⁻¹' Iic x := by
    ext ω
    simp [IsShortGapRun]
  have hf : ∀ j, P ((fun ω => intermutationDistance (mutationSite X · ω) (i + j)) ⁻¹' Iic x) =
      ENNReal.ofReal (1 - (1 - q) ^ x) := fun j => hX.measure_le hq (i + j) x
  have h1 : 0 ≤ 1 - (q : ℝ) := by linarith [q.2.2]
  have hρ : 0 ≤ 1 - (1 - (q : ℝ)) ^ x := by
    linarith [pow_le_one₀ (n := x) h1 (by linarith [q.2.1])]
  calc P.real {ω | IsShortGapRun (mutationSite X · ω) i k x}
      = (P (⋂ j ∈ Finset.range k,
          (fun ω => intermutationDistance (mutationSite X · ω) (i + j)) ⁻¹' Iic x)).toReal := by
        rw [measureReal_def, hset]
    _ = (∏ j ∈ Finset.range k,
          P ((fun ω => intermutationDistance (mutationSite X · ω) (i + j)) ⁻¹' Iic x)).toReal := by
        congr 1
        exact hind.measure_inter_preimage_eq_mul _ fun _ _ => measurableSet_Iic
    _ = (1 - (1 - q) ^ x) ^ k := by
        rw [Finset.prod_congr rfl fun j _ => hf j, Finset.prod_const, Finset.card_range,
          ← ENNReal.ofReal_pow hρ, ENNReal.toReal_ofReal (pow_nonneg hρ k)]

/-- **Runs of short distances are exponentially unlikely in the Bernoulli model.** If the bases
are mutated independently with probability `q`, `0 < q < 1`, then for every threshold `x ∈ ℕ` and
start `i`, the probability `(1 - (1 - q)^x)^k` that the `k` consecutive intermutation distances
`d i, …, d (i + k - 1)` are all at most `x` tends to `0` as `k → ∞`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem tendsto_measureReal_isShortGapRun (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0)
    (hq1 : (q : ℝ) < 1) (i x : ℕ) :
    Tendsto (fun k => P.real {ω | IsShortGapRun (mutationSite X · ω) i k x}) atTop (𝓝 0) := by
  have h : ∀ k, P.real {ω | IsShortGapRun (mutationSite X · ω) i k x} =
      (1 - (1 - q) ^ x) ^ k := fun k => hX.measureReal_isShortGapRun hq i k x
  simp_rw [h]
  have h1 : 0 < 1 - (q : ℝ) := by linarith
  have hpos : 0 < (1 - (q : ℝ)) ^ x := pow_pos h1 x
  have hle : (1 - (q : ℝ)) ^ x ≤ 1 := pow_le_one₀ h1.le (by linarith [q.2.1])
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- **Union bound for a run of short distances in the Bernoulli model.** If the bases are mutated
independently with probability `q ≠ 0`, the probability that for some start `i < n` the `k`
consecutive intermutation distances `d i, …, d (i + k - 1)` are all at most `x ∈ ℕ` is at most
`n (1 - (1 - q)^x)^k`.

Source: W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd ed.,
Wiley (1968), §VI.8. -/
theorem measureReal_exists_isShortGapRun_le (hX : IsBernoulliSiteModel X q P) (hq : q ≠ 0)
    (n k x : ℕ) :
    P.real {ω | ∃ i < n, IsShortGapRun (mutationSite X · ω) i k x} ≤
      n * (1 - (1 - q) ^ x) ^ k := by
  have hset : {ω | ∃ i < n, IsShortGapRun (mutationSite X · ω) i k x} =
      ⋃ i ∈ Finset.range n, {ω | IsShortGapRun (mutationSite X · ω) i k x} := by
    ext ω
    simp
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i _ => hX.measureReal_isShortGapRun hq i k x, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

end IsBernoulliSiteModel

/-! ### The continuous (Poisson process) model -/

/-- **Mutation positions of a Poisson process.** For a counting process `N : ℝ≥0 → Ω → ℕ` whose
points are the mutations along a chromosome (positions in bases from the origin `0`),
`poissonMutationSite N k ω` is the position of the `(k + 1)`-th point, the first time
`PoissonProcess.hittingTime N (k + 1) ω` at which the path of `N` reaches `k + 1`; so the
`k`-th mutation, counted from `0`, is at `poissonMutationSite N k ω`. When the path never
reaches `k + 1`, the hitting time, an infimum over the empty set, is `0`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
noncomputable def poissonMutationSite (N : ℝ≥0 → Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  PoissonProcess.hittingTime N (k + 1) ω

/-- **Intermutation distances of a Poisson process are interarrival times.** The intermutation
distance `d j` of the points of a counting process `N` is the interarrival time
`PoissonProcess.interarrival N (j + 1)` between its `(j + 1)`-th and `(j + 2)`-th points.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem intermutationDistance_poissonMutationSite (N : ℝ≥0 → Ω → ℕ) (ω : Ω) (j : ℕ) :
    intermutationDistance (poissonMutationSite N · ω) j = PoissonProcess.interarrival N (j + 1) ω :=
  rfl

variable {N : ℝ≥0 → Ω → ℕ} {r : ℝ≥0}

/-- **Independent intermutation distances in the Poisson model.** If the mutations are the points
of a Poisson process `N` of rate `r > 0` per base, their intermutation distances are independent.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem iIndepFun_intermutationDistance_poissonMutationSite (hN : IsPoissonProcess N r P)
    (hr : 0 < r) :
    iIndepFun (fun j ω => intermutationDistance (poissonMutationSite N · ω) j) P :=
  (hN.iIndepFun_interarrival hr).precomp (g := Nat.succ) Nat.succ_injective

/-- **Exponential intermutation distances in the Poisson model.** If the mutations are the points
of a Poisson process `N` of rate `r > 0` per base, each intermutation distance has the exponential
law of rate `r`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem hasLaw_intermutationDistance_poissonMutationSite (hN : IsPoissonProcess N r P)
    (hr : 0 < r) (j : ℕ) :
    HasLaw (fun ω => intermutationDistance (poissonMutationSite N · ω) j) (expMeasure r) P :=
  hN.hasLaw_interarrival hr (j + 1)

/-- **Distribution function of an intermutation distance in the Poisson model.** If the mutations
are the points of a Poisson process of rate `r > 0` per base, each intermutation distance is at
most `x ≥ 0` with probability `1 - e^{-r x}`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem measureReal_intermutationDistance_poissonMutationSite_le (hN : IsPoissonProcess N r P)
    (hr : 0 < r) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | intermutationDistance (poissonMutationSite N · ω) j ≤ x} =
      1 - Real.exp (-(r * x)) :=
  measureReal_le_of_hasLaw_expMeasure (NNReal.coe_pos.2 hr)
    (hasLaw_intermutationDistance_poissonMutationSite hN hr j) hx

/-- **Mean intermutation distance in the Poisson model.** If the mutations are the points of a
Poisson process of rate `r > 0` per base, each intermutation distance has mean `1 / r`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem integral_intermutationDistance_poissonMutationSite (hN : IsPoissonProcess N r P)
    (hr : 0 < r) (j : ℕ) :
    ∫ ω, intermutationDistance (poissonMutationSite N · ω) j ∂P = (r : ℝ)⁻¹ :=
  (hasLaw_intermutationDistance_poissonMutationSite hN hr j).integral_eq_inv_of_expMeasure
    (NNReal.coe_pos.2 hr)

private lemma measure_le_poissonMutationSite (hN : IsPoissonProcess N r P) (hr : 0 < r) (j : ℕ)
    {x : ℝ} (hx : 0 ≤ x) :
    P {ω | intermutationDistance (poissonMutationSite N · ω) j ≤ x} =
      ENNReal.ofReal (1 - Real.exp (-(r * x))) := by
  have := hN.isProbabilityMeasure
  rw [← measureReal_intermutationDistance_poissonMutationSite_le hN hr j hx, ofReal_measureReal]

/-- **Probability of a run of short distances in the Poisson model.** If the mutations are the
points of a Poisson process of rate `r > 0` per base, the `k` consecutive intermutation distances
`d i, …, d (i + k - 1)` are all at most `x ≥ 0` with probability `(1 - e^{-r x})^k`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem measureReal_isShortGapRun_poissonMutationSite (hN : IsPoissonProcess N r P) (hr : 0 < r)
    (i k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | IsShortGapRun (poissonMutationSite N · ω) i k x} =
      (1 - Real.exp (-(r * x))) ^ k := by
  have hind := (iIndepFun_intermutationDistance_poissonMutationSite hN hr).precomp
    (g := fun j => i + j) (add_right_injective i)
  have hset : {ω | IsShortGapRun (poissonMutationSite N · ω) i k x} =
      ⋂ j ∈ Finset.range k,
        (fun ω => intermutationDistance (poissonMutationSite N · ω) (i + j)) ⁻¹' Iic x := by
    ext ω
    simp [IsShortGapRun]
  have hf : ∀ j,
      P ((fun ω => intermutationDistance (poissonMutationSite N · ω) (i + j)) ⁻¹' Iic x) =
        ENNReal.ofReal (1 - Real.exp (-(r * x))) := fun j =>
    measure_le_poissonMutationSite hN hr (i + j) hx
  have hρ : 0 ≤ 1 - Real.exp (-(r * x)) := by
    have : Real.exp (-(r * x)) ≤ 1 :=
      Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg r.2 hx))
    linarith
  calc P.real {ω | IsShortGapRun (poissonMutationSite N · ω) i k x}
      = (P (⋂ j ∈ Finset.range k,
          (fun ω => intermutationDistance (poissonMutationSite N · ω) (i + j)) ⁻¹'
            Iic x)).toReal := by
        rw [measureReal_def, hset]
    _ = (∏ j ∈ Finset.range k,
          P ((fun ω => intermutationDistance (poissonMutationSite N · ω) (i + j)) ⁻¹'
            Iic x)).toReal := by
        congr 1
        exact hind.measure_inter_preimage_eq_mul _ fun _ _ => measurableSet_Iic
    _ = (1 - Real.exp (-(r * x))) ^ k := by
        rw [Finset.prod_congr rfl fun j _ => hf j, Finset.prod_const, Finset.card_range,
          ← ENNReal.ofReal_pow hρ, ENNReal.toReal_ofReal (pow_nonneg hρ k)]

/-- **Runs of short distances are exponentially unlikely in the Poisson model.** If the mutations
are the points of a Poisson process of rate `r > 0` per base, then for every threshold `x ≥ 0`
and start `i`, the probability `(1 - e^{-r x})^k` that the `k` consecutive intermutation
distances `d i, …, d (i + k - 1)` are all at most `x` tends to `0` as `k → ∞`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem tendsto_measureReal_isShortGapRun_poissonMutationSite (hN : IsPoissonProcess N r P)
    (hr : 0 < r) (i : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun k => P.real {ω | IsShortGapRun (poissonMutationSite N · ω) i k x}) atTop
      (𝓝 0) := by
  have h : ∀ k, P.real {ω | IsShortGapRun (poissonMutationSite N · ω) i k x} =
      (1 - Real.exp (-(r * x))) ^ k := fun k =>
    measureReal_isShortGapRun_poissonMutationSite hN hr i k hx
  simp_rw [h]
  have hpos := Real.exp_pos (-(r * x))
  have hle : Real.exp (-(r * x)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg r.2 hx))
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)

/-- **Union bound for a run of short distances in the Poisson model.** If the mutations are the
points of a Poisson process of rate `r > 0` per base, the probability that for some start `i < n`
the `k` consecutive intermutation distances `d i, …, d (i + k - 1)` are all at most `x ≥ 0` is at
most `n (1 - e^{-r x})^k`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
theorem measureReal_exists_isShortGapRun_poissonMutationSite_le (hN : IsPoissonProcess N r P)
    (hr : 0 < r) (n k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    P.real {ω | ∃ i < n, IsShortGapRun (poissonMutationSite N · ω) i k x} ≤
      n * (1 - Real.exp (-(r * x))) ^ k := by
  have hset : {ω | ∃ i < n, IsShortGapRun (poissonMutationSite N · ω) i k x} =
      ⋃ i ∈ Finset.range n, {ω | IsShortGapRun (poissonMutationSite N · ω) i k x} := by
    ext ω
    simp
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun i _ => measureReal_isShortGapRun_poissonMutationSite hN hr i k hx,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Base occupancy of a Poisson process -/

/-- **Occupancy probability of a base.** For a rate `r` per base, `occupancyProb r = 1 - e^{-r}`
is the probability that a Poisson process of rate `r` has at least one point in a base
`(s, s + 1]`, where its number of points is Poisson with mean `r`.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
(1975), ch. 4. -/
noncomputable def occupancyProb (r : ℝ≥0) : unitInterval :=
  ⟨1 - Real.exp (-r), by
    have : Real.exp (-(r : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 r.2)
    linarith, by linarith [Real.exp_pos (-(r : ℝ))]⟩

/-- **Occupied bases.** For a counting process `N : ℝ≥0 → Ω → ℕ` of mutations along a
chromosome, base `s` (the interval `(s, s + 1]`) is occupied when `N` has at least one point in
it, `N s < N (s + 1)`.

Source: J. F. C. Kingman, *Poisson Processes*, Oxford University Press (1993), ch. 4; S. Karlin,
H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press (1975), ch. 4. -/
def occupiedSite (N : ℝ≥0 → Ω → ℕ) (s : ℕ) (ω : Ω) : Bool :=
  decide (N (s : ℝ≥0) ω < N ((s + 1 : ℕ) : ℝ≥0) ω)

/-- **Base occupancy of a Poisson process is a Bernoulli model.** If the mutations are the points
of a Poisson process `N` of rate `r` per base, the bases `s = 0, 1, 2, …` are occupied
independently, each with probability `1 - e^{-r}`: recording at each base whether it carries at
least one mutation gives the discrete model with `q = 1 - e^{-r}` (`occupancyProb r`), not
`q = r`.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
(1975), ch. 4. -/
theorem isBernoulliSiteModel_occupiedSite (hN : IsPoissonProcess N r P) :
    IsBernoulliSiteModel (occupiedSite N) (occupancyProb r) P where
  isProbabilityMeasure := hN.isProbabilityMeasure
  aemeasurable s :=
    (measurable_of_countable fun p : ℕ × ℕ => decide (p.1 < p.2)).comp_aemeasurable
      ((hN.aemeasurable_apply _).prodMk (hN.aemeasurable_apply _))
  iIndepFun := by
    have h := (hN.hasIndepIncrements.nat (t := fun s : ℕ => (s : ℝ≥0))
      Nat.mono_cast).comp (fun _ (n : ℕ) => decide (n ≠ 0)) (fun _ => measurable_from_nat)
    convert h using 1
    funext s ω
    simp only [occupiedSite, Function.comp_apply, Nat.cast_add, Nat.cast_one]
    by_cases hs : N (s : ℝ≥0) ω < N ((s : ℝ≥0) + 1) ω
    · simp [hs, Nat.sub_ne_zero_of_lt hs]
    · simp [hs, Nat.sub_eq_zero_of_le (not_lt.1 hs)]
  measureReal_true s := by
    have hlaw := hN.hasLaw_sub (s := (s : ℝ≥0)) (t := ((s + 1 : ℕ) : ℝ≥0))
      (by exact_mod_cast Nat.le_succ s)
    have h1 : ((s + 1 : ℕ) : ℝ≥0) - (s : ℝ≥0) = 1 := by
      push_cast
      exact add_tsub_cancel_left _ _
    rw [h1, mul_one] at hlaw
    have hset : {ω | occupiedSite N s ω = true} =
        (fun ω => N ((s + 1 : ℕ) : ℝ≥0) ω - N (s : ℝ≥0) ω) ⁻¹' {0}ᶜ := by
      ext ω
      simp [occupiedSite, Nat.sub_ne_zero_iff_lt]
    rw [hset, measureReal_def, ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable
      (measurableSet_singleton 0).compl, hlaw.map_eq, prob_compl_eq_one_sub
      (measurableSet_singleton 0), poissonMeasure_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_nonneg _)]
    exact ENNReal.toReal_ofReal (occupancyProb r).2.1

/-- **Base occupancy matches the exponential distribution function at integers.** With
`q = 1 - e^{-r}` (`occupancyProb r`), `(1 - q)^x = e^{-r x}` for every `x ∈ ℕ`, so the geometric
distribution function `1 - (1 - q)^x` equals the exponential one `1 - e^{-r x}` at every
integer.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
(1975), ch. 4; W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd
ed., Wiley (1968), §VI.8. -/
theorem one_sub_occupancyProb_pow (r : ℝ≥0) (x : ℕ) :
    (1 - (occupancyProb r : ℝ)) ^ x = Real.exp (-(r * x)) := by
  rw [show 1 - (occupancyProb r : ℝ) = Real.exp (-r) by simp [occupancyProb], ← Real.exp_nat_mul]
  ring_nf

/-- **Positive rates give positive occupancy.** For a rate `r > 0` per base, the occupancy
probability `1 - e^{-r}` is nonzero.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
(1975), ch. 4. -/
theorem occupancyProb_ne_zero (hr : 0 < r) : occupancyProb r ≠ 0 := by
  intro h
  have h' : 1 - Real.exp (-(r : ℝ)) = 0 := congrArg Subtype.val h
  have : Real.exp (-(r : ℝ)) < 1 := by
    have := Real.exp_lt_exp.2 (show -(r : ℝ) < 0 by simpa using hr)
    rwa [Real.exp_zero] at this
  linarith

/-- **Occupied-base distances have the exponential distribution function at integers.** If the
mutations are the points of a Poisson process of rate `r > 0` per base, each intermutation
distance between occupied bases is at most `x ∈ ℕ` with probability `1 - e^{-r x}`, the value at
`x` of the distribution function of the exponential distances between the points themselves.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
(1975), ch. 4; W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. I, 3rd
ed., Wiley (1968), §VI.8. -/
theorem measureReal_intermutationDistance_occupiedSite_le (hN : IsPoissonProcess N r P)
    (hr : 0 < r) (j x : ℕ) :
    P.real {ω | intermutationDistance (mutationSite (occupiedSite N) · ω) j ≤ x} =
      1 - Real.exp (-(r * x)) := by
  rw [(isBernoulliSiteModel_occupiedSite hN).measureReal_intermutationDistance_le
    (occupancyProb_ne_zero hr) j x, one_sub_occupancyProb_pow]

/-- **`q = r` overestimates the occupancy probability.** For every rate `r > 0` per base,
`1 - e^{-r} < r`, so the occupancy probability of a base is strictly below the rate, the mean
number of points in the base.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
(1975), ch. 4. -/
theorem occupancyProb_lt (hr : 0 < r) : (occupancyProb r : ℝ) < r := by
  have := Real.one_sub_lt_exp_neg (x := (r : ℝ)) (by simpa using hr.ne')
  change 1 - Real.exp (-(r : ℝ)) < r
  linarith

/-- **`q = r` is a first-order approximation.** As the rate `r` per base tends to `0` from
above, `(1 - e^{-r}) / r → 1`: the occupancy probability `1 - e^{-r}` and the rate `r` agree to
first order. Equivalently, a Poisson process of rate `λ > 0` has at least one point in an interval
of length `h` with probability `1 - e^{-λ h} = λ h + o(h)` as `h → 0⁺`.

Source: S. Karlin, H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press
(1975), ch. 4. -/
theorem tendsto_one_sub_exp_neg_div :
    Tendsto (fun r : ℝ => (1 - Real.exp (-r)) / r) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) 1 0 := by
    have := ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).const_sub 1
    simpa using this
  refine hd.tendsto_slope_zero_right.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x _
  simp [div_eq_inv_mul]

end Domains.Biology.CancerGenomics.IntermutationDistance
