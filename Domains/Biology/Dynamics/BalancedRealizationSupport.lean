/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.BalancedRealizationLP
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import MathlibExt.Analysis.Convex.RationalLinearFeasibility
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Supports of balanced realizations

One support pattern is a choice of a binary indicator for each off-diagonal rate. There
are only finitely many attainable patterns. Uniform lower and upper rate bounds can thus
be chosen without losing any *pattern*, even for an unbounded feasible polyhedron.
The bounds are existential: this result does not supply the solver with numerical bounds.
For the dense problem, averaging witnesses gives one realization containing every possible
reaction. Minimizing a linear sum of rates is not the same as minimizing their number.

Sources: Szederkényi–Hangos, *Finding complex balanced and detailed balanced realizations
of chemical reaction networks*, arXiv:1010.4477, §§3.1, 4.1. Support arguments derived here.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.BalancedRealizationLP

open Matrix Finset

variable {S V R : Type*} [Fintype V] [DecidableEq V]

/-- Nonnegative column variables that match `M` and satisfy the additional homogeneous
balance rows `B` (use `complexMatrix` or `detailedMatrix` at the prescribed state).

Sources: Szederkényi–Hangos, §3, equations (25), (28), (32), (35). -/
def balancedFeasible (Y : Matrix S V ℕ) (M : Matrix S V ℝ) (B : Matrix R (V × V) ℝ) :
    Set (V × V → ℝ) := {y | 0 ≤ y ∧ dynamicsMatrix Y *ᵥ y = dynamicsRhs M ∧ B *ᵥ y = 0}

/-- Stack the dynamics and balance rows into a single LP, reversing rows with negative
right-hand sides. Its phase-one slack sum attains a least value of zero exactly when the
balanced-realization constraints are feasible. This also covers negative entries of `M`.

Sources: Szederkényi–Hangos, §2.5, Theorem 2.1 and §3, equations (25), (28), (32), (35). -/
theorem balancedFeasible_iff_zeroSlack [Fintype S] [Fintype R] (Y : Matrix S V ℕ)
    (M : Matrix S V ℝ) (B : Matrix R (V × V) ℝ) :
    let A := fromRows (dynamicsMatrix Y) B
    let b : (Option S × V) ⊕ R → ℝ := Sum.elim (dynamicsRhs M) 0
    let A' := of fun i j => if b i < 0 then -A i j else A i j
    (balancedFeasible Y M B).Nonempty ↔ IsLeast {v : ℝ | ∃ y z, 0 ≤ y ∧ 0 ≤ z ∧
      A' *ᵥ y + z = (fun i => |b i|) ∧ ∑ i, z i = v} 0 := by
  intro A b A'
  rw [← (phaseOne A' (fun i => |b i|) (fun i => abs_nonneg (b i))).2]
  have row (y : V × V → ℝ) : A' *ᵥ y = (fun i => |b i|) ↔ A *ᵥ y = b := by
    simp only [funext_iff]
    apply forall_congr'
    intro i
    by_cases h : b i < 0 <;> simp [A', mulVec_apply_eq_sum, h, abs_of_neg, abs_of_nonneg,
      le_of_not_gt, Finset.sum_neg_distrib]
  simp_rw [row]
  constructor
  · rintro ⟨y, hy, hd, hb⟩
    exact ⟨y, hy, funext fun i => Sum.rec (congrFun hd) (congrFun hb) i⟩
  · rintro ⟨y, hy, he⟩
    exact ⟨y, hy, funext fun i => congrFun he (.inl i), funext fun i => congrFun he (.inr i)⟩

/-- Rational input has a rational witness exactly when its real realization LP is feasible.
The two matrices and the padded right side are the same formulas over either field. Here
`B` contains the balance rows with their prescribed rational activities already evaluated.

Sources: Derived from Szederkényi–Hangos, §3, and Goemans, *Linear Programming* (1994),
§11.2, Theorem 15 (rational witnesses). -/
theorem rational_feasible_iff (Y : Matrix S V ℕ) (M : Matrix S V ℚ) (B : Matrix R (V × V) ℚ) :
    (balancedFeasible Y (M.map (Rat.cast : ℚ → ℝ)) (B.map Rat.cast)).Nonempty ↔
      ∃ q : V × V → ℚ, 0 ≤ q ∧ dynamicsMatrix Y *ᵥ q = dynamicsRhs M ∧ B *ᵥ q = 0 := by
  let A := fromRows (dynamicsMatrix Y) B
  let b := Sum.elim (dynamicsRhs M) (0 : R → ℚ)
  have hD : (dynamicsMatrix (k := ℚ) Y).map (Rat.cast : ℚ → ℝ) = dynamicsMatrix Y := by
    ext ⟨s, j⟩ ⟨i, l⟩
    by_cases h : j = l
    · subst l
      cases s <;> by_cases hi : i = j <;> simp [dynamicsMatrix, blockDiagonal_apply, hi]
    · simp [dynamicsMatrix, blockDiagonal_apply, h]
  have hcast (y : V × V → ℝ) :
      A.map (Rat.cast : ℚ → ℝ) *ᵥ y = (fun i => (b i : ℝ)) ↔
        dynamicsMatrix Y *ᵥ y = dynamicsRhs (M.map Rat.cast) ∧ (B.map Rat.cast) *ᵥ y = 0 := by
    rw [show A = _ from rfl, fromRows_map, hD, fromRows_mulVec]
    constructor
    · intro h
      refine ⟨funext fun ⟨s, j⟩ => ?_, funext fun i => ?_⟩
      · cases s with
        | none => simpa [b, dynamicsRhs] using congrFun h (.inl (none, j))
        | some s => simpa [b, dynamicsRhs] using congrFun h (.inl (some s, j))
      · simpa [b] using congrFun h (.inr i)
    · rintro ⟨hd, hb⟩
      rw [hd, hb]
      funext i
      rcases i with ⟨_ | s, j⟩ | i <;> simp [b, dynamicsRhs]
  constructor
  · rintro ⟨y, hy, hd, hb⟩
    obtain ⟨q, hq, he⟩ := MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq A b hy
      ((hcast y).mpr ⟨hd, hb⟩)
    exact ⟨q, hq, funext fun i => congrFun he (.inl i), funext fun i => congrFun he (.inr i)⟩
  · rintro ⟨q, hq, hd, hb⟩
    have he : A *ᵥ q = b := by rw [show A = _ from rfl, fromRows_mulVec, hd, hb]
    refine ⟨fun p => (q p : ℝ), ?_, (hcast _).mp ?_⟩
    · intro p
      exact Rat.cast_nonneg.mpr (show (0 : ℚ) ≤ q p from hq p)
    · funext i
      exact ((Rat.castHom ℝ).map_mulVec A q i).symm.trans
        (congrArg (Rat.castHom ℝ) (congrFun he i))

/-- One feasible vector is positive in every coordinate that is positive in *some* feasible
vector. This includes diagonal magnitudes and indexed off-diagonal edges. When `Yᵀ` is
injective, the latter are precisely the directed reactions between distinct complexes.

Sources: Derived here from the fixed-complex LP of Szederkényi–Hangos, §3, in connection
with dense realizations (§4.1). -/
theorem exists_full_support (Y : Matrix S V ℕ) (M : Matrix S V ℝ) (B : Matrix R (V × V) ℝ)
    (h : (balancedFeasible Y M B).Nonempty) :
    ∃ y ∈ balancedFeasible Y M B, ∀ p, (0 < y p ↔ ∃ u ∈ balancedFeasible Y M B, 0 < u p) := by
  classical
  let F := balancedFeasible Y M B
  have avg {u v : V × V → ℝ} (hu : u ∈ F) (hv : v ∈ F) : (2 : ℝ)⁻¹ • (u + v) ∈ F := by
    obtain ⟨hu0, hu1, hu2⟩ := hu
    obtain ⟨hv0, hv1, hv2⟩ := hv
    refine ⟨fun p => mul_nonneg (by norm_num) (add_nonneg (hu0 p) (hv0 p)), ?_, ?_⟩
    · rw [mulVec_smul, mulVec_add, hu1, hv1, ← two_smul ℝ, smul_smul]
      norm_num
    · rw [mulVec_smul, mulVec_add, hu2, hv2, add_zero, smul_zero]
  have cover (s : Finset (V × V)) : ∃ y ∈ F, ∀ p ∈ s, (∃ u ∈ F, 0 < u p) → 0 < y p := by
    induction s using Finset.induction_on with
    | empty => exact ⟨h.choose, h.choose_spec, by simp⟩
    | @insert q s _ ih =>
      obtain ⟨y, hy, hs⟩ := ih
      by_cases hq : ∃ u ∈ F, 0 < u q
      · obtain ⟨u, hu, hpos⟩ := hq
        refine ⟨_, avg hu hy, fun p hp hr => mul_pos (by norm_num) ?_⟩
        rcases mem_insert.mp hp with rfl | hp
        · exact add_pos_of_pos_of_nonneg hpos (hy.1 _)
        · exact add_pos_of_nonneg_of_pos (hu.1 p) (hs p hp hr)
      · refine ⟨y, hy, fun p hp hr => ?_⟩
        rcases mem_insert.mp hp with rfl | hp
        · exact (hq hr).elim
        · exact hs p hp hr
  obtain ⟨y, hy, hs⟩ := cover univ
  exact ⟨y, hy, fun p => ⟨fun hp => ⟨y, hy, hp⟩, hs p (mem_univ p)⟩⟩

/-- There are common constants `0 < ε ≤ U` such that each off-diagonal support mask `s`
occurs exactly when the balance LP has a witness with `ε bₚ ≤ yₚ ≤ U bₚ` for each
edge coordinate, where `bₚ` is the zero-one indicator of `s`. Their sum counts the positive
indexed off-diagonal entries. If `Yᵀ` is injective, the columns name distinct complexes and
this is also the number of directed chemical reactions. The bounds preserve masks, not all
feasible rates.

Sources: Binary formulation derived here for the sparse/dense search of Szederkényi–Hangos,
§4.1. -/
theorem exists_support_bounds (Y : Matrix S V ℕ) (M : Matrix S V ℝ) (B : Matrix R (V × V) ℝ) :
    ∃ ε U : ℝ, 0 < ε ∧ ε ≤ U ∧ ∀ s : Finset {p : V × V // p.1 ≠ p.2},
      (∃ y ∈ balancedFeasible Y M B, ∀ p : {q : V × V // q.1 ≠ q.2}, p ∈ s ↔ 0 < y p) ↔
      ∃ y ∈ balancedFeasible Y M B, ∀ p : {q : V × V // q.1 ≠ q.2},
        ε * (if p ∈ s then 1 else 0) ≤ y p ∧ y p ≤ U * (if p ∈ s then 1 else 0) := by
  classical
  let E := {p : V × V // p.1 ≠ p.2}
  let F := balancedFeasible Y M B
  let hasMask (s : Finset E) (y : V × V → ℝ) := y ∈ F ∧ ∀ p : E, p ∈ s ↔ 0 < y p
  let pick (s : Finset E) := if h : ∃ y, hasMask s y then h.choose else 0
  let vals : Finset ℝ := insert 1 (univ.image fun q : Finset E × E => pick q.1 q.2)
  let pos := vals.filter (0 < ·)
  have hv : 1 ∈ vals := mem_insert_self ..
  have hp : 1 ∈ pos := mem_filter.mpr ⟨hv, zero_lt_one⟩
  let ε := pos.min' ⟨1, hp⟩
  let U := vals.max' ⟨1, hv⟩
  have he : 0 < ε := (mem_filter.mp (pos.min'_mem _)).2
  refine ⟨ε, U, he, (pos.min'_le _ hp).trans (vals.le_max' _ hv), fun s => ⟨?_, ?_⟩⟩
  · intro h
    have hh : ∃ y, hasMask s y := h
    have hm : hasMask s (pick s) := by simpa [pick, hh] using hh.choose_spec
    refine ⟨_, hm.1, fun p => ?_⟩
    have hvp : pick s p ∈ vals := mem_insert_of_mem (mem_image.mpr ⟨(s, p), mem_univ _, rfl⟩)
    by_cases hps : p ∈ s
    · simpa [hps] using And.intro (pos.min'_le _ (mem_filter.mpr ⟨hvp, (hm.2 p).mp hps⟩))
        (vals.le_max' _ hvp)
    · have hz : pick s p = 0 := le_antisymm (le_of_not_gt (hps ∘ (hm.2 p).mpr)) (hm.1.1 p)
      simp [hps, hz]
  · rintro ⟨y, hy, h⟩
    refine ⟨y, hy, fun p => ?_⟩
    by_cases hp : p ∈ s
    · exact ⟨fun _ => he.trans_le (by simpa [hp] using (h p).1), fun _ => hp⟩
    · exact ⟨fun hmem => (hp hmem).elim,
        fun hpos => (not_lt_of_ge (by simpa [hp] using (h p).2) hpos).elim⟩

end Domains.Biology.Dynamics.BalancedRealizationLP
