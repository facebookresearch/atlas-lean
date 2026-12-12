/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LTL.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import MathlibExt.Order.Fin.ClampedUntil

/-!
# Satisfaction domains and violation of numerical temporal specifications

Abstracting the numerical constants of a specification gives free parameters. We evaluate the
existing LTL syntax on the measured trace prolonged by its last sample. Domains are sets of
parameters, not sets of traces. In particular, strict comparisons can give nonclosed domains.

Sources: A. Rizk, G. Batt, F. Fages and S. Soliman, “A general computational method for
robustness analysis with applications to synthetic gene networks”, *Bioinformatics* 25 (2009),
i169–i178, §§2.1–2.3, https://doi.org/10.1093/bioinformatics/btp200.
-/

@[expose] public section

open Cslib.LTL Set
open scoped ENNReal

namespace SystemsBiology

/-- A sample of `d` state variables is a time, a concentration vector, and a derivative vector,
all real-valued. There is no interpolation between samples.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.1, doi:10.1093/bioinformatics/btp200. -/
abbrev NumericalSample (d : ℕ) := ℝ × (Fin d → ℝ) × (Fin d → ℝ)

/-- A numerical trace with `n + 1` samples of `d` variables is a sequence indexed from `0` to
`n` whose time coordinates are strictly increasing.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.1, doi:10.1093/bioinformatics/btp200. -/
structure NumericalTrace (n d : ℕ) where
  /-- At each of the `n + 1` positions, the time, concentrations and derivatives of `d` variables.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.1, doi:10.1093/bioinformatics/btp200. -/
  sample : Fin (n + 1) → NumericalSample d
  /-- If one sample precedes another, its time is strictly smaller.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.1, doi:10.1093/bioinformatics/btp200. -/
  time_strictMono : StrictMono (fun i => (sample i).1)

/-- A parameterized real linear comparison is `form s y < 0` if strict, and `form s y ≤ 0`
otherwise. Its left-hand side is affine in the sample `s` for fixed constants `y`, and affine
in the `q` real constants for a fixed sample of `d` variables. Thus a threshold, or a coefficient
of a measured concentration, can be a parameter.

Sources: Rizk, Batt, Fages and Soliman (2009), §§2.1–2.2, doi:10.1093/bioinformatics/btp200. -/
structure NumericalAtom (d q : ℕ) where
  /-- The signed left-hand side, separately affine in the sample and the parameter vector.

Sources: Rizk, Batt, Fages and Soliman (2009), §§2.1–2.2, doi:10.1093/bioinformatics/btp200. -/
  form : NumericalSample d →ᵃ[ℝ] (EuclideanSpace ℝ (Fin q) →ᵃ[ℝ] ℝ)
  /-- `true` selects strict inequality; `false` includes the boundary.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.1, doi:10.1093/bioinformatics/btp200. -/
  strict : Bool

variable {n d q : ℕ}

/-- At a numerical sample `s`, the atom `a` holds at the parameter vector `y` when its signed
left-hand side at `(s,y)` is negative (strict comparison) or nonpositive (weak comparison).

Sources: Rizk, Batt, Fages and Soliman (2009), §§2.1–2.2, doi:10.1093/bioinformatics/btp200. -/
def NumericalAtom.Holds (y : EuclideanSpace ℝ (Fin q)) (s : NumericalSample d)
    (a : NumericalAtom d q) : Prop :=
  if a.strict then a.form s y < 0 else a.form s y ≤ 0

namespace NumericalTrace

variable (T : NumericalTrace n d)

/-- The infinite suffix of `T` starting at `i` reads sample `min (i + k) n` at offset `k`:
all positions beyond the last sample repeat it.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.1, doi:10.1093/bioinformatics/btp200. -/
def runFrom (i : Fin (n + 1)) (k : ℕ) : NumericalSample d :=
  T.sample (Fin.clamp (i.val + k) n)

/-- At position `i` of a nonempty numerical trace, the satisfaction domain of a formula `φ` with
`q` abstracted real constants consists of the vectors `y` at which `φ` holds on the suffix
starting at `i`, with its last sample repeated forever.

Sources: Rizk, Batt, Fages and Soliman (2009), §§2.1–2.2, Eq. (1),
doi:10.1093/bioinformatics/btp200. -/
def satisfactionDomainAt (i : Fin (n + 1)) (φ : Formula (NumericalAtom d q)) :
    Set (EuclideanSpace ℝ (Fin q)) :=
  {y | Satisfies (NumericalAtom.Holds y) (T.runFrom i) φ}

private theorem shift_runFrom (i : Fin (n + 1)) (t : ℕ) :
    Cslib.Semantics.shiftSeq (T.runFrom i) t = T.runFrom (Fin.clamp (i.val + t) n) := by
  funext u
  apply congrArg T.sample
  apply Fin.ext
  change min (i.val + (u + t)) n = min (min (i.val + t) n + u) n
  omega

private theorem offset_iff (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin q)) (t : ℕ)
    (φ : Formula (NumericalAtom d q)) :
    SatisfiesAt (NumericalAtom.Holds y) (T.runFrom i) t φ ↔
      y ∈ T.satisfactionDomainAt (Fin.clamp (i.val + t) n) φ := by
  rw [SatisfiesAt, shift_runFrom]
  rfl

variable (i : Fin (n + 1)) (φ ψ : Formula (NumericalAtom d q))

/-- The domain of an atom at `i` is the strict or weak affine halfspace it defines at sample `i`.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_atom (a : NumericalAtom d q) :
    T.satisfactionDomainAt i (.atom a) = {y | NumericalAtom.Holds y (T.sample i) a} := by
  have h : Fin.clamp (i.val + 0) n = i := by
    apply Fin.ext
    change min (i.val + 0) n = i.val
    have := i.isLt
    omega
  ext y
  change NumericalAtom.Holds y (T.sample (Fin.clamp (i.val + 0) n)) a ↔ _
  rw [h]
  rfl

/-- Truth has the whole parameter space as its domain at every sample.

Sources: Derived here from the Boolean semantics in Rizk et al. (2009), §2.1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_top :
    T.satisfactionDomainAt i (.top : Formula (NumericalAtom d q)) = univ := rfl

/-- Negation complements the satisfaction domain at `i`.

Sources: Rizk, Batt, Fages and Soliman (2009), §§2.1–2.2, doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_not :
    T.satisfactionDomainAt i (.not φ) = (T.satisfactionDomainAt i φ)ᶜ := rfl

/-- The domain of a conjunction at `i` is the intersection of its two domains there.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_and : T.satisfactionDomainAt i (.and φ ψ) =
    T.satisfactionDomainAt i φ ∩ T.satisfactionDomainAt i ψ := rfl

/-- The domain of a disjunction at `i` is the union of its two domains there.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_or : T.satisfactionDomainAt i (φ.or ψ) =
    T.satisfactionDomainAt i φ ∪ T.satisfactionDomainAt i ψ := by
  ext y
  exact Satisfies.or_iff

/-- The domain of an implication at `i` is the complement of the antecedent's domain union
 the consequent's domain.

Sources: Derived here from Boolean implication in Rizk et al. (2009), §2.1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_imp : T.satisfactionDomainAt i (φ.imp ψ) =
    (T.satisfactionDomainAt i φ)ᶜ ∪ T.satisfactionDomainAt i ψ := by
  rw [Formula.imp, satisfactionDomainAt_or, satisfactionDomainAt_not]

/-- The domain of next at `i` is the domain at `min (i + 1) n`, including when `i = n`.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.1, doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_next : T.satisfactionDomainAt i (.next φ) =
    T.satisfactionDomainAt (Fin.clamp (i.val + 1) n) φ := by
  ext y
  exact T.offset_iff i y 1 φ

/-- The domain of `φ` until `ψ` at `i` is the union over `i ≤ j ≤ n` of the domain of `ψ`
at `j` intersected with the domains of `φ` at every `k` in `[i,j)`. In particular `j = i`
requires no occurrence of `φ`.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_until : T.satisfactionDomainAt i (.until φ ψ) =
    ⋃ j, ⋃ (_ : i ≤ j), T.satisfactionDomainAt j ψ ∩
      ⋂ k, ⋂ (_ : i ≤ k), ⋂ (_ : k < j), T.satisfactionDomainAt k φ := by
  ext y
  change Satisfies _ _ (.until φ ψ) ↔ _
  rw [Satisfies.until_iff]
  simp only [offset_iff, mem_iUnion, exists_prop, mem_inter_iff, mem_iInter]
  exact Fin.exists_clamp_until_iff i (fun k => y ∈ T.satisfactionDomainAt k φ)
    (fun j => y ∈ T.satisfactionDomainAt j ψ)

/-- The domain of eventually at `i` is the union of the domains at all `j` from `i` to `n`.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_eventually : T.satisfactionDomainAt i φ.eventually =
    ⋃ j, ⋃ (_ : i ≤ j), T.satisfactionDomainAt j φ := by
  simp [Formula.eventually, satisfactionDomainAt_until, satisfactionDomainAt_top]

/-- The domain of globally at `i` is the intersection of the domains at all `j` from `i` to `n`.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomainAt_always : T.satisfactionDomainAt i φ.always =
    ⋂ j, ⋂ (_ : i ≤ j), T.satisfactionDomainAt j φ := by
  simp [Formula.always, satisfactionDomainAt_not, satisfactionDomainAt_eventually]

/-- The satisfaction domain of the whole trace is the domain at its first sample (index `0`).

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Eq. (1) and Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
def satisfactionDomain (φ : Formula (NumericalAtom d q)) : Set (EuclideanSpace ℝ (Fin q)) :=
  T.satisfactionDomainAt 0 φ

/-- The list of affine comparisons occurring in `φ`, in left-to-right order, with repetitions.
The two branches of a binary connective occupy consecutive blocks of coordinates.

Sources: Derived here from Rizk et al. (2009), §2.2, Proposition 1,
doi:10.1093/bioinformatics/btp200. -/
def signAtoms : Formula (NumericalAtom d q) → List (NumericalAtom d q)
  | .atom a => [a]
  | .top => []
  | .not f | .next f => signAtoms f
  | .and f g | .until f g => signAtoms f ++ signAtoms g

/-- Evaluate a formula at sample `i` of a finite Boolean trace. Row `k` gives the truth of the
`k`-th atomic occurrence at each sample. Extra rows past the occurrence list are ignored.
`next` repeats the final sample and `until` checks a witness from `i` through the last sample.

Sources: Derived here from Rizk et al. (2009), §§2.1–2.2, doi:10.1093/bioinformatics/btp200. -/
def evalSigns : (f : Formula (NumericalAtom d q)) →
    (ℕ → Fin (n + 1) → Bool) → Fin (n + 1) → Bool
  | .atom _, b, i => b 0 i
  | .top, _, _ => true
  | .not f, b, i => !(evalSigns f b i)
  | .next f, b, i => evalSigns f b (Fin.clamp (i.val + 1) n)
  | .and f g, b, i => evalSigns f b i && evalSigns g (fun k => b (k + (signAtoms f).length)) i
  | .until f g, b, i => decide (∃ j, i ≤ j ∧
      evalSigns g (fun k => b (k + (signAtoms f).length)) j = true ∧
      ∀ k, i ≤ k → k < j → evalSigns f b k = true)

/-- A Boolean table assigns a bit to each atomic occurrence of `φ` at every sample `0, …, n`.
Accept it when finite Boolean LTL evaluation at `0` returns true: `next` stops at `n`, and
`until` tests each possible witness with its strictly earlier guard positions. This test inspects
only the bits and the formula structure; it neither evaluates real inequalities nor solves for
a parameter vector.

Sources: Derived here from Rizk et al. (2009), §§2.1–2.2, doi:10.1093/bioinformatics/btp200. -/
def acceptsSignPattern (φ : Formula (NumericalAtom d q))
    (b : Fin (signAtoms φ).length → Fin (n + 1) → Bool) : Bool :=
  evalSigns φ (fun k => if h : k < (signAtoms φ).length then b ⟨k, h⟩ else fun _ => false) 0

private def Reads (y : EuclideanSpace ℝ (Fin q)) (l : List (NumericalAtom d q))
    (b : ℕ → Fin (n + 1) → Bool) : Prop :=
  ∀ k (hk : k < l.length) j, b k j = true ↔ NumericalAtom.Holds y (T.sample j) l[k]

private theorem reads_append {y : EuclideanSpace ℝ (Fin q)} {l r : List (NumericalAtom d q)}
    {b : ℕ → Fin (n + 1) → Bool} (h : T.Reads y (l ++ r) b) :
    T.Reads y l b ∧ T.Reads y r (fun k => b (k + l.length)) := by
  constructor
  · intro k hk j
    rw [List.getElem_append_left' hk r]
    exact h k _ j
  · intro k hk j
    rw [List.getElem_append_right' l hk]
    exact h _ _ j

private theorem evalSigns_iff (y : EuclideanSpace ℝ (Fin q)) (f : Formula (NumericalAtom d q)) :
    ∀ (b : ℕ → Fin (n + 1) → Bool), T.Reads y (signAtoms f) b → ∀ i,
      evalSigns f b i = true ↔ y ∈ T.satisfactionDomainAt i f := by
  induction f with
  | atom a =>
    intro b h i
    rw [T.satisfactionDomainAt_atom]
    exact h 0 (by simp [signAtoms]) i
  | top => exact fun _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  | not f ih =>
    intro b h i
    rw [T.satisfactionDomainAt_not]
    simpa [evalSigns] using not_congr (ih b h i)
  | next f ih =>
    intro b h i
    rw [T.satisfactionDomainAt_next]
    exact ih b h _
  | and f g hf hg =>
    intro b h i
    obtain ⟨hl, hr⟩ := T.reads_append (l := signAtoms f) (r := signAtoms g) h
    rw [T.satisfactionDomainAt_and]
    simpa only [evalSigns, Bool.and_eq_true, mem_inter_iff] using
      and_congr (hf _ hl i) (hg _ hr i)
  | «until» f g hf hg =>
    intro b h i
    obtain ⟨hl, hr⟩ := T.reads_append (l := signAtoms f) (r := signAtoms g) h
    rw [T.satisfactionDomainAt_until]
    simp only [evalSigns, decide_eq_true_eq, hf _ hl, hg _ hr, mem_iUnion, exists_prop,
      mem_inter_iff, mem_iInter]

/-- On a trace `T` of `n + 1` samples, the domain of `φ` is the union over the finite Boolean
sign tables accepted at position zero. Each cell intersects the strict or weak affine halfspaces
(or their complements) prescribed by the table at every occurrence and sample. Inconsistent
tables have empty cells and need not be screened for geometric feasibility.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, Proposition 1;
the finite Boolean sign-table construction is derived here. doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomain_finite_halfspace_cells :
    T.satisfactionDomain φ = ⋃ b ∈ Finset.univ.filter (fun b => acceptsSignPattern (n := n) φ b),
      ⋂ a : Fin (signAtoms φ).length, ⋂ j : Fin (n + 1),
        {y | NumericalAtom.Holds y (T.sample j) (signAtoms φ)[a.val] ↔ b a j = true} := by
  classical
  ext y
  simp only [mem_iUnion, exists_prop, mem_iInter, mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  have correct (b : Fin (signAtoms φ).length → Fin (n + 1) → Bool)
      (h : ∀ (a : Fin (signAtoms φ).length) j,
        NumericalAtom.Holds y (T.sample j) (signAtoms φ)[a.val] ↔ b a j = true) :
      acceptsSignPattern φ b = true ↔ y ∈ T.satisfactionDomain φ := by
    apply T.evalSigns_iff
    intro k hk j
    simpa only [dite_eq_left hk] using (h ⟨k, hk⟩ j).symm
  constructor
  · intro hy
    let b (a : Fin (signAtoms φ).length) (j : Fin (n + 1)) : Bool :=
      decide (NumericalAtom.Holds y (T.sample j) (signAtoms φ)[a.val])
    have h (a : Fin (signAtoms φ).length) (j : Fin (n + 1)) :
        NumericalAtom.Holds y (T.sample j) (signAtoms φ)[a.val] ↔ b a j = true := by simp [b]
    exact ⟨b, (correct b h).mpr hy, h⟩
  · rintro ⟨b, hb, h⟩
    exact (correct b h).mp hb

-- Name the structures induced by the selected metric rather than synthesizing the default.
local notation "edistSpace(" m ")" =>
  @PseudoMetricSpace.toPseudoEMetricSpace _ (@MetricSpace.toPseudoMetricSpace _ m)
local notation "metricTopology(" m ")" =>
  @UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@MetricSpace.toPseudoMetricSpace _ m))

/-- Violation at the original constants `y` is their infimum distance in the chosen metric `m`
to the satisfying vectors of `φ` on `T` (`∞` for an empty domain). The default is Euclidean.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
noncomputable def violationDegree (φ : Formula (NumericalAtom d q)) (y : EuclideanSpace ℝ (Fin q))
    (m : MetricSpace (EuclideanSpace ℝ (Fin q)) := inferInstance) : ℝ≥0∞ :=
  @Metric.infEDist _ edistSpace(m) y (T.satisfactionDomain φ)

/-- For a metric `m` on parameter space (Euclidean by default), the satisfaction degree at `y`
is `1 / (1 + vd)`, where `vd` uses this same metric. Inversion sends `∞` to zero.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
noncomputable def satisfactionDegree (φ : Formula (NumericalAtom d q))
    (y : EuclideanSpace ℝ (Fin q)) (m : MetricSpace (EuclideanSpace ℝ (Fin q)) := inferInstance) :
    ℝ≥0∞ := (1 + T.violationDegree φ y m)⁻¹

variable (y : EuclideanSpace ℝ (Fin q)) [m : MetricSpace (EuclideanSpace ℝ (Fin q))]

/-- Violation is nonnegative for every metric, finite trace, formula and original constant vector.

Sources: Derived here from the distance definition in Rizk et al. (2009), §2.3,
doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_nonneg : 0 ≤ T.violationDegree φ y m := zero_le

/-- Violation in `m` vanishes exactly on the closure in `m` of the satisfaction domain. This
includes strict atomic comparisons; no closedness is assumed.

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_eq_zero_iff_mem_closure :
    T.violationDegree φ y m = 0 ↔ y ∈ @closure _ metricTopology(m) (T.satisfactionDomain φ) :=
  (@Metric.mem_closure_iff_infEDist_zero _ edistSpace(m) y _).symm

/-- If the domain of `φ` on `T` is closed in `m`, violation in `m` at `y` vanishes exactly when
`φ` with constants `y` holds from the initial sample of `T` with its last state repeated.

Sources: Derived here from Rizk et al. (2009), §§2.2–2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_eq_zero_iff_satisfies
    (h : @IsClosed _ metricTopology(m) (T.satisfactionDomain φ)) :
    T.violationDegree φ y m = 0 ↔ Satisfies (NumericalAtom.Holds y) (T.runFrom 0) φ :=
  (@Metric.mem_iff_infEDist_zero_of_closed _ edistSpace(m) y _ h).symm

/-- In every metric, violation at `y` is infinite exactly when no instantiation satisfies `φ`.

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_eq_top_iff : T.violationDegree φ y m = ∞ ↔ T.satisfactionDomain φ = ∅ :=
  @Metric.infEDist_eq_top_iff _ m.toPseudoMetricSpace _ y

/-- If every instantiation satisfying `φ` on `T` satisfies `ψ` on `T`, weakening `φ` to `ψ`
cannot increase violation at the same vector `y` in the same metric `m`.

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_anti (h : T.satisfactionDomain φ ⊆ T.satisfactionDomain ψ) :
    T.violationDegree ψ y m ≤ T.violationDegree φ y m :=
  @Metric.infEDist_anti _ edistSpace(m) y _ _ h

/-- For fixed `T` and `φ`, violation is continuous in the topology of the chosen metric `m`,
even for an empty or nonclosed domain (with values in the extended nonnegative reals).

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem continuous_violationDegree :
    @Continuous _ _ metricTopology(m) _ (fun y => T.violationDegree φ y m) :=
  @Metric.continuous_infEDist _ edistSpace(m) _

/-- In each metric `m`, the satisfaction degree at the original vector belongs to `[0,1]`.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_mem_Icc : T.satisfactionDegree φ y m ∈ Icc 0 1 :=
  ⟨zero_le, ENNReal.inv_le_one.mpr le_self_add⟩

/-- In every metric, satisfaction degree vanishes at `y` exactly when the domain is empty.

Sources: Derived here from Rizk et al. (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_eq_zero_iff :
    T.satisfactionDegree φ y m = 0 ↔ T.satisfactionDomain φ = ∅ := by
  simp [satisfactionDegree, ENNReal.inv_eq_zero, violationDegree_eq_top_iff]

/-- Enlarging the satisfaction domain from that of `φ` to that of `ψ` on the same trace cannot
decrease satisfaction degree at `y` in the same metric `m`.

Sources: Derived here from Rizk et al. (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_mono (h : T.satisfactionDomain φ ⊆ T.satisfactionDomain ψ) :
    T.satisfactionDegree φ y m ≤ T.satisfactionDegree ψ y m :=
  ENNReal.inv_le_inv' (add_le_add_right (T.violationDegree_anti (m := m) φ ψ y h) 1)

/-- For fixed `T` and `φ`, satisfaction degree is continuous in the topology of the metric `m`
used to measure violation.

Sources: Derived here from Rizk et al. (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem continuous_satisfactionDegree :
    @Continuous _ _ metricTopology(m) _ (fun y => T.satisfactionDegree φ y m) := by
  let _ := metricTopology(m)
  exact (continuous_const.add (T.continuous_violationDegree (m := m) φ)).fun_inv

/-- With a satisfaction domain closed in `m`, the normalized degree in `m` is one exactly when
the original constants satisfy the formula on the trace completed by its final sample.

Sources: Derived here from Rizk et al. (2009), §§2.2–2.3, doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_eq_one_iff_satisfies
    (h : @IsClosed _ metricTopology(m) (T.satisfactionDomain φ)) :
    T.satisfactionDegree φ y m = 1 ↔ Satisfies (NumericalAtom.Holds y) (T.runFrom 0) φ := by
  rw [satisfactionDegree, ENNReal.inv_eq_one,
    ← T.violationDegree_eq_zero_iff_satisfies (m := m) φ y h]
  simpa only [add_zero] using
    (ENNReal.add_right_inj (a := 1) (b := T.violationDegree φ y m) (c := 0) ENNReal.one_ne_top)

end NumericalTrace
end SystemsBiology
