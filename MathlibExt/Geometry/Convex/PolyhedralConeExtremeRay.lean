/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Extreme rays of a polyhedral cone and the rank of their active constraints

For a real matrix `A` with rows indexed by `ι` and columns by `D`, `polyhedralCone A` is the pointed
cone `{x | 0 ≤ A x}` (componentwise). When `A` has rank `|D|`, so that the cone is pointed, a
nonzero `r` in the cone spans an extreme ray exactly when the rows of `A` that vanish at `r` have
rank `|D| - 1` (`hull_singleton_isFaceOf_polyhedralCone_iff_rank`).

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, Eq. (4) (the cone `P(A)` and
pointedness by `rank A = d`) and "The binary approach", Lemma 2,
https://doi.org/10.1186/1471-2105-5-175.
-/

@[expose] public section

namespace MetaMathlibExt

open Matrix Module

/-- **Polyhedral cone of a matrix.** For a real matrix `A` with rows indexed by `ι` and columns by
`D`, the pointed cone `P(A) = {x ∈ ℝ^D | 0 ≤ (A x)ᵢ for every row i}`. As a set it is the cone
`{x | -A x ≤ 0}` that `MathlibExt.Combinatorics.HPolyhedronRecessionConeWanted.polyhedralCone`
gives for `-A` when `ι` and `D` are `Fin m` and `Fin n`; here it is a `PointedCone`, so that its
faces are defined.

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, Eq. (4),
https://doi.org/10.1186/1471-2105-5-175. -/
def polyhedralCone {ι D : Type*} [Fintype D] (A : Matrix ι D ℝ) : PointedCone ℝ (D → ℝ) where
  carrier := {x | ∀ i, 0 ≤ (A *ᵥ x) i}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i
    simpa [Matrix.mulVec_add] using add_nonneg (hx i) (hy i)
  smul_mem' := by
    rintro ⟨a, ha⟩ x hx i
    change 0 ≤ (A *ᵥ (a • x)) i
    simpa [Matrix.mulVec_smul] using mul_nonneg ha (hx i)

variable {ι D : Type*} [Fintype D]

private theorem mem_polyhedralCone {A : Matrix ι D ℝ} {x : D → ℝ} :
    x ∈ polyhedralCone A ↔ ∀ i, 0 ≤ (A *ᵥ x) i :=
  Iff.rfl

/-- The rows of `A` indexed by `Z`, applied to `x`, are the corresponding entries of `A x`. -/
private theorem submatrix_mulVec_apply (A : Matrix ι D ℝ) (p : ι → Prop) (x : D → ℝ)
    (i : {i // p i}) : (A.submatrix (Subtype.val : {i // p i} → ι) id *ᵥ x) i = (A *ᵥ x) i :=
  rfl

/-- Rank–nullity for the linear map of a matrix. -/
private theorem rank_add_finrank_ker {κ : Type*} (B : Matrix κ D ℝ) :
    B.rank + finrank ℝ (LinearMap.ker B.mulVecLin) = Fintype.card D := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

/-- **Rank criterion for extreme rays of a pointed polyhedral cone.** Let `A` be a real matrix with
rows indexed by `ι` and columns by `D`, of rank `|D|`, so that the polyhedral cone
`P(A) = {x | 0 ≤ A x}` is pointed. Let `r ≠ 0` lie in `P(A)` and let `A_{Z(r)}` be the submatrix of
the rows of `A` that are active at `r`, those with `(A r)ᵢ = 0`. Then the ray of `r` (its
nonnegative multiples) is a face of `P(A)`, that is, `r` spans an extreme ray of `P(A)`, if and only
if `A_{Z(r)}` has rank `|D| - 1`.

Source: J. Gagneur and S. Klamt, "Computation of elementary modes: a unifying framework and the
new binary approach", BMC Bioinformatics 5 (2004), 175, Results, "The binary approach", Lemma 2,
which takes the zero-set characterization of Definition 1 as its notion of extreme ray,
https://doi.org/10.1186/1471-2105-5-175; derived here: the proof, for extreme rays as faces. -/
theorem hull_singleton_isFaceOf_polyhedralCone_iff_rank [Finite ι] (A : Matrix ι D ℝ)
    (hA : A.rank = Fintype.card D) {r : D → ℝ} (hr : r ∈ polyhedralCone A) (hr0 : r ≠ 0) :
    (PointedCone.hull ℝ {r}).IsFaceOf (polyhedralCone A) ↔
      (A.submatrix (Subtype.val : {i // (A *ᵥ r) i = 0} → ι) id).rank =
        Fintype.card D - 1 := by
  set AZ := A.submatrix (Subtype.val : {i // (A *ᵥ r) i = 0} → ι) id with hAZ
  set K := LinearMap.ker AZ.mulVecLin with hK
  have hmemK : ∀ x : D → ℝ, x ∈ K ↔ ∀ i, (A *ᵥ r) i = 0 → (A *ᵥ x) i = 0 := by
    intro x
    rw [hK, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro h i hi
      have := congrFun h ⟨i, hi⟩
      rwa [submatrix_mulVec_apply] at this
    · intro h
      funext i
      rw [submatrix_mulVec_apply]
      exact h i i.2
  have hrK : r ∈ K := (hmemK r).2 fun _ hi => hi
  have hspan_le : Submodule.span ℝ {r} ≤ K := (Submodule.span_singleton_le_iff_mem _ _).2 hrK
  have hspan : finrank ℝ (Submodule.span ℝ {r}) = 1 := finrank_span_singleton hr0
  have hnull : AZ.rank + finrank ℝ K = Fintype.card D := rank_add_finrank_ker AZ
  have hKpos : 1 ≤ finrank ℝ K := by
    rw [← hspan]
    exact Submodule.finrank_mono hspan_le
  constructor
  · intro hface
    -- Every vector of `K` is a multiple of `r`.
    have hle : K ≤ Submodule.span ℝ {r} := by
      intro z hz
      have hz' := (hmemK z).1 hz
      classical
      have := Fintype.ofFinite ι
      let c : ι → ℝ := fun i => if (A *ᵥ r) i = 0 then 0 else |(A *ᵥ z) i| / (A *ᵥ r) i
      have hc : ∀ i, 0 ≤ c i := by
        intro i
        by_cases hi : (A *ᵥ r) i = 0
        · simp [c, hi]
        · simp only [c, hi, ite_false]
          exact div_nonneg (abs_nonneg _) (hr i)
      set S := ∑ i, c i with hS
      have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hc i
      set ε : ℝ := 1 / (1 + S) with hε
      have h1S : 0 < 1 + S := by linarith
      have hεpos : 0 < ε := by positivity
      have key : ∀ i, ε * |(A *ᵥ z) i| ≤ (A *ᵥ r) i := by
        intro i
        by_cases hi : (A *ᵥ r) i = 0
        · rw [hz' i hi, abs_zero, mul_zero]
          exact hr i
        · have hpos : 0 < (A *ᵥ r) i := lt_of_le_of_ne (hr i) (Ne.symm hi)
          have hci : c i ≤ S := Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)
          simp only [c, hi, ite_false] at hci
          have h1 : |(A *ᵥ z) i| ≤ S * (A *ᵥ r) i := (div_le_iff₀ hpos).mp hci
          rw [hε, one_div, inv_mul_eq_div, div_le_iff₀ h1S]
          nlinarith
      have hplus : r + ε • z ∈ polyhedralCone A := by
        intro i
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [neg_abs_le ((A *ᵥ z) i), key i]
      have hminus : r - ε • z ∈ polyhedralCone A := by
        intro i
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [le_abs_self ((A *ᵥ z) i), key i]
      have hsum : (r + ε • z) + (r - ε • z) ∈ PointedCone.hull ℝ {r} :=
        PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, by rw [two_smul]; abel⟩
      obtain ⟨t, _, htr⟩ :=
        PointedCone.mem_hull_singleton.mp (hface.mem_of_add_mem_left hplus hminus hsum)
      have h : ε • z = (t - 1) • r := by
        rw [sub_smul, one_smul, htr]
        abel
      refine Submodule.mem_span_singleton.mpr ⟨(t - 1) / ε, ?_⟩
      rw [div_eq_inv_mul, mul_smul, ← h, inv_smul_smul₀ hεpos.ne']
    have hKeq : K = Submodule.span ℝ {r} := le_antisymm hle hspan_le
    rw [hKeq, hspan] at hnull
    omega
  · intro hrank
    have hK1 : finrank ℝ K = 1 := by omega
    have hKeq : Submodule.span ℝ {r} = K :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan, hK1])
    -- `A` is injective: its kernel is trivial.
    have hinj : ∀ x : D → ℝ, A *ᵥ x = 0 → x = 0 := by
      intro x hx
      have h0 : finrank ℝ (LinearMap.ker A.mulVecLin) = 0 := by
        have := rank_add_finrank_ker A
        omega
      have hbot := Submodule.finrank_eq_zero.mp h0
      have hxk : x ∈ LinearMap.ker A.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, hx]
      rw [hbot] at hxk
      exact (Submodule.mem_bot ℝ).mp hxk
    refine PointedCone.IsFaceOf.of_mem_of_add_mem_left ?_ ?_
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := PointedCone.mem_hull_singleton.mp hx
      exact (polyhedralCone A).smul_mem ha hr
    · intro x y hx hy hxy
      obtain ⟨t, _, htr⟩ := PointedCone.mem_hull_singleton.mp hxy
      have hxK : x ∈ K := by
        refine (hmemK x).2 fun i hi => ?_
        have hsum : (A *ᵥ x) i + (A *ᵥ y) i = t * (A *ᵥ r) i := by
          rw [← Pi.add_apply, ← Matrix.mulVec_add, ← htr, Matrix.mulVec_smul, Pi.smul_apply,
            smul_eq_mul]
        rw [hi, mul_zero] at hsum
        linarith [mem_polyhedralCone.mp hx i, mem_polyhedralCone.mp hy i]
      rw [← hKeq] at hxK
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hxK
      rcases le_or_gt 0 s with hs | hs
      · exact PointedCone.mem_hull_singleton.mpr ⟨s, hs, rfl⟩
      · exfalso
        apply hr0
        apply hinj
        funext i
        have h1 := mem_polyhedralCone.mp hx i
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h1
        have h2 := mem_polyhedralCone.mp hr i
        have h3 : (A *ᵥ r) i ≤ 0 := by nlinarith
        exact le_antisymm h3 h2

end MetaMathlibExt
