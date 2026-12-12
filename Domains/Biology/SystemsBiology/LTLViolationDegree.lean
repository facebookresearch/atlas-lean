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

private theorem finite_atom_support (φ : Formula (NumericalAtom d q)) :
    ∃ A : Finset (NumericalAtom d q), ∀ y z : EuclideanSpace ℝ (Fin q),
      (∀ a ∈ A, ∀ j, NumericalAtom.Holds y (T.sample j) a ↔ NumericalAtom.Holds z (T.sample j) a) →
      ∀ r : ℕ → Fin (n + 1), Satisfies (NumericalAtom.Holds y) (fun k => T.sample (r k)) φ ↔
        Satisfies (NumericalAtom.Holds z) (fun k => T.sample (r k)) φ := by
  classical
  induction φ with
  | atom a => exact ⟨{a}, fun _ _ h r => h a (Finset.mem_singleton_self _) (r 0)⟩
  | top => exact ⟨∅, fun _ _ _ _ => Iff.rfl⟩
  | not φ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun y z h r => not_congr (hA y z h r)⟩
  | next φ ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A, fun y z h r => hA y z h (fun k => r (k + 1))⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨A, hA⟩ := ihφ
    obtain ⟨B, hB⟩ := ihψ
    refine ⟨A ∪ B, fun y z h r => ?_⟩
    exact and_congr (hA y z (fun a ha => h a (Finset.mem_union_left _ ha)) r)
      (hB y z (fun a ha => h a (Finset.mem_union_right _ ha)) r)
  | «until» φ ψ ihφ ihψ =>
    obtain ⟨A, hA⟩ := ihφ
    obtain ⟨B, hB⟩ := ihψ
    refine ⟨A ∪ B, fun y z h r => ?_⟩
    apply exists_congr
    intro t
    exact and_congr (hB y z (fun a ha => h a (Finset.mem_union_right _ ha)) (fun k => r (k + t)))
      (forall_congr' fun u => forall_congr' fun _ =>
        hA y z (fun a ha => h a (Finset.mem_union_left _ ha)) (fun k => r (k + u)))

/-- For any formula `φ` on the finite numerical trace `T`, its domain is a finite union of
cells. A cell fixes the truth value of each atom in a finite family `A` at each of the `n + 1`
samples. Each factor is the corresponding affine halfspace if the bit is true, and its
complement otherwise. Thus each cell is a finite intersection of strict or weak affine
halfspaces; boundaries need not be included.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.2, following Proposition 1;
the finite sign-pattern representation is derived here. doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDomain_finite_halfspace_cells :
    ∃ (A : Finset (NumericalAtom d q)) (B : Finset (Fin (n + 1) → A → Bool)),
      T.satisfactionDomain φ = ⋃ b ∈ B, ⋂ j, ⋂ a : A,
        {y | NumericalAtom.Holds y (T.sample j) a.val ↔ b j a = true} := by
  classical
  obtain ⟨A, hA⟩ := T.finite_atom_support φ
  let pattern (y : EuclideanSpace ℝ (Fin q)) (j : Fin (n + 1)) (a : A) : Bool :=
    decide (NumericalAtom.Holds y (T.sample j) a.val)
  refine ⟨A, Finset.univ.filter (fun b => ∃ x ∈ T.satisfactionDomain φ, pattern x = b), ?_⟩
  ext y
  simp only [mem_iUnion, exists_prop, mem_iInter, mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · intro hy
    exact ⟨pattern y, ⟨y, hy, rfl⟩, fun j a => by simp [pattern]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hy⟩
    apply (hA x y ?_ (fun k => Fin.clamp (0 + k) n)).mp hx
    intro a ha j
    simpa only [pattern, decide_eq_true_eq] using (hy j ⟨a, ha⟩).symm

/-- For the original constant vector `y`, violation is its infimum Euclidean distance to the
satisfying vectors of `φ` on `T`, in the extended nonnegative reals (`∞` for the empty domain).

Sources: Rizk, Batt, Fages and Soliman (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
noncomputable def violationDegree (φ : Formula (NumericalAtom d q)) (y : EuclideanSpace ℝ (Fin q)) :
    ℝ≥0∞ := Metric.infEDist y (T.satisfactionDomain φ)

/-- The continuous satisfaction degree is `1 / (1 + vd)` where `vd` is the violation degree
at `y`. Extended nonnegative real inversion sends `∞` to zero.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
noncomputable def satisfactionDegree (φ : Formula (NumericalAtom d q))
    (y : EuclideanSpace ℝ (Fin q)) : ℝ≥0∞ := (1 + T.violationDegree φ y)⁻¹

variable (y : EuclideanSpace ℝ (Fin q))

/-- Violation is nonnegative for every finite trace, formula and original constant vector.

Sources: Derived here from the distance definition in Rizk et al. (2009), §2.3,
doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_nonneg : 0 ≤ T.violationDegree φ y := zero_le

/-- Violation vanishes exactly on the closure of the satisfaction domain, including for strict
atomic comparisons; no closedness hypothesis is imposed.

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_eq_zero_iff_mem_closure :
    T.violationDegree φ y = 0 ↔ y ∈ closure (T.satisfactionDomain φ) :=
  Metric.mem_closure_iff_infEDist_zero.symm

/-- If the domain of `φ` on `T` is closed, violation at `y` vanishes exactly when the formula
with constants `y` holds from the initial sample of `T` with the last state repeated.

Sources: Derived here from Rizk et al. (2009), §§2.2–2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_eq_zero_iff_satisfies (h : IsClosed (T.satisfactionDomain φ)) :
    T.violationDegree φ y = 0 ↔ Satisfies (NumericalAtom.Holds y) (T.runFrom 0) φ :=
  (Metric.mem_iff_infEDist_zero_of_closed h).symm

/-- The violation at any constant vector is infinite exactly when no instantiation satisfies `φ`.

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_eq_top_iff : T.violationDegree φ y = ∞ ↔ T.satisfactionDomain φ = ∅ :=
  Metric.infEDist_eq_top_iff

/-- If every instantiation satisfying `φ` on `T` satisfies `ψ` on `T`, weakening `φ` to `ψ`
cannot increase the violation at the same original vector `y`.

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem violationDegree_anti (h : T.satisfactionDomain φ ⊆ T.satisfactionDomain ψ) :
    T.violationDegree ψ y ≤ T.violationDegree φ y := Metric.infEDist_anti h

/-- For fixed `T` and `φ`, violation is continuous in the original parameter vector, even for
an empty or nonclosed domain (with values in the extended nonnegative reals).

Sources: Derived here from Rizk et al. (2009), §2.3, doi:10.1093/bioinformatics/btp200. -/
theorem continuous_violationDegree : Continuous (T.violationDegree φ) := Metric.continuous_infEDist

/-- At every original parameter vector the satisfaction degree belongs to `[0,1]`.

Sources: Rizk, Batt, Fages and Soliman (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_mem_Icc : T.satisfactionDegree φ y ∈ Icc 0 1 :=
  ⟨zero_le, ENNReal.inv_le_one.mpr (le_self_add)⟩

/-- Satisfaction degree vanishes at `y` exactly when the satisfaction domain is empty.

Sources: Derived here from Rizk et al. (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_eq_zero_iff :
    T.satisfactionDegree φ y = 0 ↔ T.satisfactionDomain φ = ∅ := by
  simp [satisfactionDegree, ENNReal.inv_eq_zero, violationDegree_eq_top_iff]

/-- Enlarging the satisfaction domain from that of `φ` to that of `ψ` on the same trace cannot
decrease the satisfaction degree at `y`.

Sources: Derived here from Rizk et al. (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_mono (h : T.satisfactionDomain φ ⊆ T.satisfactionDomain ψ) :
    T.satisfactionDegree φ y ≤ T.satisfactionDegree ψ y :=
  ENNReal.inv_le_inv' (add_le_add_right (T.violationDegree_anti φ ψ y h) 1)

/-- Satisfaction degree is continuous in the real parameter vector for fixed `T` and `φ`.

Sources: Derived here from Rizk et al. (2009), §2.3, Eq. (2), doi:10.1093/bioinformatics/btp200. -/
theorem continuous_satisfactionDegree : Continuous (T.satisfactionDegree φ) :=
  (continuous_const.add (T.continuous_violationDegree φ)).fun_inv

/-- With a closed satisfaction domain, the normalized degree is one exactly when the original
constants satisfy the formula on the trace completed by its final sample.

Sources: Derived here from Rizk et al. (2009), §§2.2–2.3, doi:10.1093/bioinformatics/btp200. -/
theorem satisfactionDegree_eq_one_iff_satisfies (h : IsClosed (T.satisfactionDomain φ)) :
    T.satisfactionDegree φ y = 1 ↔ Satisfies (NumericalAtom.Holds y) (T.runFrom 0) φ := by
  rw [satisfactionDegree, ENNReal.inv_eq_one, ← T.violationDegree_eq_zero_iff_satisfies φ y h]
  simpa only [add_zero] using
    (ENNReal.add_right_inj (a := 1) (b := T.violationDegree φ y) (c := 0) ENNReal.one_ne_top)

end NumericalTrace
end SystemsBiology
