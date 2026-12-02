/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Topology.Algebra.Group.Units

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
# Invariant inner products and linear groups with compact closure

Let `V` be a finite-dimensional real normed space and let `H` be a subgroup of the group
`(V →L[ℝ] V)ˣ` of invertible continuous linear endomorphisms of `V`. We prove that `V` carries an
`H`-invariant inner product if and only if `H` has compact closure in `(V →L[ℝ] V)ˣ`. Inner
products are represented by bilinear forms `B : LinearMap.BilinForm ℝ V` that are symmetric
(`B.IsSymm`) and positive definite (`0 < B v v` for `v ≠ 0`); `B` is `H`-invariant if
`B (h x) (h y) = B x y` for all `h ∈ H` and `x, y ∈ V`, that is, if `H ≤ B.isometryUnits`, where
`B.isometryUnits` is the group of continuous linear automorphisms of `V` preserving `B`.

* If `B` is an `H`-invariant positive definite form, then `H` lies in the group of operators
  preserving `B`, which is closed and bounded in `V →L[ℝ] V`, hence compact; so `H` has compact
  closure. Symmetry of `B` is not needed for this direction.
* If the closure `K` of `H` is compact, then averaging an inner product over `K` with respect to a
  Haar measure of `K` gives an `H`-invariant inner product.

We also show that, for a subgroup of the units of a Hausdorff topological monoid, compactness of
the closure can equivalently be tested in the monoid itself (here: in `V →L[ℝ] V` instead of
`(V →L[ℝ] V)ˣ`).

## Main declarations

* `Subgroup.isCompact_closure_iff_isCompact_closure_image_val`: compactness of the closure of a
  subgroup of `Mˣ` is equivalent to compactness of the closure of its image in `M`.
* `LinearMap.BilinForm.isometryUnits`: the group of continuous linear automorphisms preserving a
  bilinear form, with `LinearMap.BilinForm.isCompact_isometryUnits` (it is compact when the form is
  positive definite) and `LinearMap.BilinForm.isCompact_setOf_apply_apply_eq` (the same in
  `V →L[ℝ] V`).
* `LinearMap.BilinForm.isCompact_closure_of_le_isometryUnits`: a subgroup preserving a positive
  definite bilinear form has compact closure.
* `Subgroup.exists_isSymm_le_isometryUnits_of_isCompact_closure`: a subgroup with compact closure
  preserves some inner product.
* `Subgroup.exists_isSymm_le_isometryUnits_iff_isCompact_closure`: the resulting equivalence, and
  `Subgroup.exists_isSymm_le_isometryUnits_iff_isCompact_closure_image_val`, the same with the
  closure taken in `V →L[ℝ] V`.
* `Subgroup.exists_isSymm_le_isometryUnits_of_isCompact`,
  `Subgroup.exists_isSymm_le_isometryUnits_of_finite`: compact and finite subgroups preserve an
  inner product.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Lemma 3.13.
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Metric MeasureTheory Topology

/-! ### Testing compactness of the closure in the monoid -/

namespace Subgroup

variable {M : Type*} [Monoid M] [TopologicalSpace M] [ContinuousMul M] [T2Space M]

/-- For a subgroup `H` of the group of units `Mˣ` of a Hausdorff topological monoid `M`, the
closure of `H` in `Mˣ` is compact if and only if the closure in `M` of the image of `H` under the
inclusion `Mˣ → M` is compact. -/
theorem isCompact_closure_iff_isCompact_closure_image_val (H : Subgroup Mˣ) :
    IsCompact (_root_.closure (H : Set Mˣ)) ↔
      IsCompact (_root_.closure (Units.val '' (H : Set Mˣ))) := by
  constructor
  · intro hK
    have hK' : IsCompact (Units.val '' _root_.closure (H : Set Mˣ)) := hK.image Units.continuous_val
    exact hK'.of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono _root_.subset_closure) hK'.isClosed)
  · intro hS
    set S := _root_.closure (Units.val '' (H : Set Mˣ))
    set T : Set (M × Mᵐᵒᵖ) := S ×ˢ (MulOpposite.op '' S)
    have hTc : IsCompact T := hS.prod (hS.image MulOpposite.continuous_op)
    have hTcl : IsClosed T :=
      isClosed_closure.prod (MulOpposite.opHomeomorph.isClosedMap _ isClosed_closure)
    have hsub : (H : Set Mˣ) ⊆ Units.embedProduct M ⁻¹' T := by
      intro u hu
      refine ⟨_root_.subset_closure ⟨u, hu, rfl⟩, ?_⟩
      exact ⟨((u⁻¹ : Mˣ) : M), _root_.subset_closure ⟨u⁻¹, H.inv_mem hu, rfl⟩, rfl⟩
    have hpre : IsCompact (Units.embedProduct M ⁻¹' T) :=
      Units.isClosedEmbedding_embedProduct.isCompact_preimage hTc
    exact hpre.of_isClosed_subset isClosed_closure
      (closure_minimal hsub (hTcl.preimage Units.continuous_embedProduct))

end Subgroup

/-! ### The isometry group of a bilinear form -/

section Isometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The continuous linear automorphisms of `V` that are isometries of a bilinear form `B`, that
is, the units `u` of `V →L[ℝ] V` with `B (u x) (u y) = B x y` for all `x, y ∈ V`, as a subgroup
of `(V →L[ℝ] V)ˣ`. -/
def LinearMap.BilinForm.isometryUnits (B : LinearMap.BilinForm ℝ V) :
    Subgroup (V →L[ℝ] V)ˣ where
  carrier := {u | ∀ x y, B ((u : V →L[ℝ] V) x) ((u : V →L[ℝ] V) y) = B x y}
  one_mem' := fun x y => rfl
  mul_mem' := fun {u w} hu hw x y => by
    simp only [Units.val_mul, mul_apply_eq_comp]
    rw [hu, hw]
  inv_mem' := fun {u} hu x y => by
    rw [← hu]
    simp only [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_apply_eq_self]

/-- A unit `u` of `V →L[ℝ] V` lies in `B.isometryUnits` if and only if `B (u x) (u y) = B x y`
for all `x, y ∈ V`. -/
@[simp]
theorem LinearMap.BilinForm.mem_isometryUnits_iff {B : LinearMap.BilinForm ℝ V}
    {u : (V →L[ℝ] V)ˣ} :
    u ∈ B.isometryUnits ↔ ∀ x y, B ((u : V →L[ℝ] V) x) ((u : V →L[ℝ] V) y) = B x y :=
  Iff.rfl

end Isometry

/-! ### Bilinear forms on finite-dimensional spaces -/

section BilinForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A bilinear form on a finite-dimensional real normed space, as a continuous bilinear map. -/
private noncomputable def toContinuousBilin (B : LinearMap.BilinForm ℝ V) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ B)

private theorem toContinuousBilin_apply (B : LinearMap.BilinForm ℝ V) (v w : V) :
    toContinuousBilin B v w = B v w :=
  rfl

/-- A positive definite bilinear form on a finite-dimensional real normed space is bounded below
by a positive multiple of the squared norm. -/
private theorem exists_pos_mul_norm_sq_le (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : ∃ c, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ B v v := by
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨1, one_pos, fun v => ?_⟩
    rw [Subsingleton.elim v 0]
    simp
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hcont : Continuous fun v : V => B v v :=
    (toContinuousBilin B).continuous₂.comp (continuous_id.prodMk continuous_id)
  have hne : (sphere (0 : V) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne hcont.continuousOn
  have hu0 : u ≠ 0 := ne_zero_of_mem_unit_sphere ⟨u, hu⟩
  refine ⟨B u u, hB u hu0, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hw : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hw
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  have h' : B u u * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right h (sq_nonneg _)
  calc B u u * ‖v‖ ^ 2 ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) * ‖v‖ ^ 2 := h'
    _ = B v v := by field_simp

/-- The operators preserving a positive definite bilinear form `B` form a bounded subset of
`V →L[ℝ] V`. -/
private theorem exists_norm_le_of_preserves (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    ∃ R, ∀ T : V →L[ℝ] V, (∀ x y, B (T x) (T y) = B x y) → ‖T‖ ≤ R := by
  obtain ⟨c, hc, hlow⟩ := exists_pos_mul_norm_sq_le B hB
  set C := ‖toContinuousBilin B‖
  refine ⟨Real.sqrt (C / c), fun T hT => ?_⟩
  refine T.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_
  have hup : B v v ≤ C * ‖v‖ ^ 2 := by
    have := (toContinuousBilin B).le_opNorm₂ v v
    rw [toContinuousBilin_apply, Real.norm_eq_abs] at this
    calc B v v ≤ |B v v| := le_abs_self _
      _ ≤ C * ‖v‖ * ‖v‖ := this
      _ = C * ‖v‖ ^ 2 := by ring
  have hsq : ‖T v‖ ^ 2 ≤ C / c * ‖v‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm]
    calc c * ‖T v‖ ^ 2 ≤ B (T v) (T v) := hlow _
      _ = B v v := hT v v
      _ ≤ C * ‖v‖ ^ 2 := hup
  calc ‖T v‖ = Real.sqrt (‖T v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (C / c * ‖v‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (C / c) * ‖v‖ := by
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

namespace LinearMap.BilinForm

variable (B : LinearMap.BilinForm ℝ V)

/-- The operators `T` with `B (T x) (T y) = B x y` for all `x, y` form a closed subset of
`V →L[ℝ] V`, for any bilinear form `B` on a finite-dimensional real normed space `V`. -/
theorem isClosed_setOf_apply_apply_eq :
    IsClosed {T : V →L[ℝ] V | ∀ x y, B (T x) (T y) = B x y} := by
  simp only [ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ continuous_const
  exact (toContinuousBilin B).continuous₂.comp
    ((ContinuousLinearMap.apply ℝ V x).continuous.prodMk
      (ContinuousLinearMap.apply ℝ V y).continuous)

/-- For a positive definite bilinear form `B` (`0 < B v v` for `v ≠ 0`) on a finite-dimensional
real normed space `V`, the operators `T` with `B (T x) (T y) = B x y` for all `x, y` form a
compact subset of `V →L[ℝ] V`. -/
theorem isCompact_setOf_apply_apply_eq (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    IsCompact {T : V →L[ℝ] V | ∀ x y, B (T x) (T y) = B x y} := by
  have : ProperSpace (V →L[ℝ] V) := FiniteDimensional.proper ℝ _
  obtain ⟨R, hR⟩ := exists_norm_le_of_preserves B hB
  exact (isCompact_closedBall 0 R).of_isClosed_subset B.isClosed_setOf_apply_apply_eq
    fun T hT => mem_closedBall_zero_iff.mpr (hR T hT)

/-- The group `B.isometryUnits` of continuous linear automorphisms preserving a bilinear form `B`
is closed in `(V →L[ℝ] V)ˣ`, for `V` a finite-dimensional real normed space. -/
theorem isClosed_isometryUnits : IsClosed (B.isometryUnits : Set (V →L[ℝ] V)ˣ) :=
  B.isClosed_setOf_apply_apply_eq.preimage Units.continuous_val

end LinearMap.BilinForm

end BilinForm

/-! ### Invariant inner products -/

section Invariant

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Invariant forms give compact closure.** Let `V` be a finite-dimensional real normed space,
`B` a positive definite bilinear form on `V` (`0 < B v v` for every `v ≠ 0`) and `H` a subgroup of
`(V →L[ℝ] V)ˣ` preserving `B` (`H ≤ B.isometryUnits`, that is, `B (h x) (h y) = B x y` for all
`h ∈ H` and `x, y ∈ V`). Then the closure of `H` in `(V →L[ℝ] V)ˣ` is compact. -/
theorem LinearMap.BilinForm.isCompact_closure_of_le_isometryUnits (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) {H : Subgroup (V →L[ℝ] V)ˣ} (hH : H ≤ B.isometryUnits) :
    IsCompact (_root_.closure (H : Set (V →L[ℝ] V)ˣ)) := by
  rw [Subgroup.isCompact_closure_iff_isCompact_closure_image_val]
  have hO := B.isCompact_setOf_apply_apply_eq hB
  refine hO.of_isClosed_subset isClosed_closure (closure_minimal ?_ hO.isClosed)
  rintro _ ⟨h, hh, rfl⟩
  exact mem_isometryUnits_iff.mp (hH hh)

/-- **The orthogonal group of a positive definite form is compact.** For a positive definite
bilinear form `B` (`0 < B v v` for every `v ≠ 0`) on a finite-dimensional real normed space `V`,
the group `B.isometryUnits` of continuous linear automorphisms of `V` preserving `B` is a compact
subset of `(V →L[ℝ] V)ˣ`. -/
theorem LinearMap.BilinForm.isCompact_isometryUnits (B : LinearMap.BilinForm ℝ V)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : IsCompact (B.isometryUnits : Set (V →L[ℝ] V)ˣ) := by
  have h := B.isCompact_closure_of_le_isometryUnits hB le_rfl
  rwa [B.isClosed_isometryUnits.closure_eq] at h

/-- An inner product on a finite-dimensional real vector space, built from a basis: the sum of
the products of the coordinates. -/
private noncomputable def basisInner (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] : LinearMap.BilinForm ℝ V :=
  ∑ i, ((Module.finBasis ℝ V).coord i).smulRight ((Module.finBasis ℝ V).coord i)

private theorem basisInner_apply (v w : V) :
    basisInner V v w = ∑ i, (Module.finBasis ℝ V).repr v i * (Module.finBasis ℝ V).repr w i := by
  simp [basisInner, LinearMap.sum_apply]

private theorem basisInner_comm (v w : V) : basisInner V v w = basisInner V w v := by
  simp only [basisInner_apply, mul_comm]

private theorem basisInner_self_nonneg (v : V) : 0 ≤ basisInner V v v := by
  rw [basisInner_apply]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

private theorem basisInner_self_pos {v : V} (hv : v ≠ 0) : 0 < basisInner V v v := by
  rw [basisInner_apply]
  obtain ⟨i, hi⟩ : ∃ i, (Module.finBasis ℝ V).repr v i ≠ 0 := by
    by_contra! h
    exact hv ((Module.finBasis ℝ V).ext_elem fun i => by simp [h i])
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ _, mul_self_pos.mpr hi⟩

/-- **Averaging over a compact closure.** Let `V` be a finite-dimensional real normed space and
`H` a subgroup of `(V →L[ℝ] V)ˣ` whose closure is compact. Then `V` has an `H`-invariant inner
product: a symmetric bilinear form `B` with `0 < B v v` for every `v ≠ 0` and
`H ≤ B.isometryUnits` (`B (h x) (h y) = B x y` for all `h ∈ H` and `x, y ∈ V`). -/
theorem Subgroup.exists_isSymm_le_isometryUnits_of_isCompact_closure (H : Subgroup (V →L[ℝ] V)ˣ)
    (hH : IsCompact (_root_.closure (H : Set (V →L[ℝ] V)ˣ))) :
    ∃ B : LinearMap.BilinForm ℝ V, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      H ≤ B.isometryUnits := by
  set K := H.topologicalClosure
  have : CompactSpace K := isCompact_iff_compactSpace.mp (by rwa [H.topologicalClosure_coe])
  let _ : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  set μ : Measure K := Measure.haar
  set B₀ := basisInner V
  -- The action of `k ∈ K` used in the average: `v ↦ k⁻¹ v`.
  set g : K → V →L[ℝ] V := fun k => (((k : (V →L[ℝ] V)ˣ)⁻¹ : (V →L[ℝ] V)ˣ) : V →L[ℝ] V)
  have hg : Continuous g := Units.continuous_coe_inv.comp continuous_subtype_val
  have hcont : ∀ v w : V, Continuous fun k : K => B₀ (g k v) (g k w) := fun v w =>
    (toContinuousBilin B₀).continuous₂.comp
      (((ContinuousLinearMap.apply ℝ V v).continuous.comp hg).prodMk
        ((ContinuousLinearMap.apply ℝ V w).continuous.comp hg))
  have hint : ∀ v w : V, Integrable (fun k : K => B₀ (g k v) (g k w)) μ := fun v w =>
    (hcont v w).integrable_of_hasCompactSupport
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
  let B : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ (fun v w => ∫ k, B₀ (g k v) (g k w) ∂μ)
    (fun v v' w => by
      simp only [map_add, LinearMap.add_apply]
      exact integral_add (hint v w) (hint v' w))
    (fun c v w => by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      exact integral_const_mul c _)
    (fun v w w' => by
      simp only [map_add]
      exact integral_add (hint v w) (hint v w'))
    (fun c v w => by
      simp only [map_smul, smul_eq_mul]
      exact integral_const_mul c _)
  have hBapply : ∀ v w, B v w = ∫ k, B₀ (g k v) (g k w) ∂μ := fun _ _ => rfl
  refine ⟨B, ⟨fun v w => ?_⟩, fun v hv => ?_, fun h hh =>
    LinearMap.BilinForm.mem_isometryUnits_iff.mpr fun x y => ?_⟩
  · simp only [hBapply, B₀, basisInner_comm (g _ v)]
  · rw [hBapply, integral_pos_iff_support_of_nonneg (fun k => basisInner_self_nonneg _) (hint v v)]
    have hsupp : Function.support (fun k : K => B₀ (g k v) (g k v)) = univ := by
      refine eq_univ_of_forall fun k => (basisInner_self_pos fun h0 => hv ?_).ne'
      have hkv : ((k : (V →L[ℝ] V)ˣ) : V →L[ℝ] V) (g k v) = v := by
        rw [← mul_apply_eq_comp, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          one_apply_eq_self]
      rw [← hkv, h0, map_zero]
    rw [hsupp]
    exact isOpen_univ.measure_pos μ univ_nonempty
  · set hK : K := ⟨h, H.le_topologicalClosure hh⟩
    have hfun : (fun k : K => B₀ (g k ((h : V →L[ℝ] V) x)) (g k ((h : V →L[ℝ] V) y))) =
        fun k => (fun k' : K => B₀ (g k' x) (g k' y)) (hK⁻¹ * k) := by
      funext k
      simp only [g, Subgroup.coe_mul, Subgroup.coe_inv, hK, mul_inv_rev, inv_inv, Units.val_mul,
        mul_apply_eq_comp]
    rw [hBapply, hBapply, hfun]
    exact integral_mul_left_eq_self (fun k' : K => B₀ (g k' x) (g k' y)) hK⁻¹

/-- Let `V` be a finite-dimensional real normed space. Every compact subgroup `H` of
`(V →L[ℝ] V)ˣ` preserves some inner product: a symmetric bilinear form `B` with `0 < B v v` for
every `v ≠ 0` and `H ≤ B.isometryUnits`. -/
theorem Subgroup.exists_isSymm_le_isometryUnits_of_isCompact (H : Subgroup (V →L[ℝ] V)ˣ)
    (hH : IsCompact (H : Set (V →L[ℝ] V)ˣ)) :
    ∃ B : LinearMap.BilinForm ℝ V, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      H ≤ B.isometryUnits :=
  H.exists_isSymm_le_isometryUnits_of_isCompact_closure (by rwa [hH.isClosed.closure_eq])

/-- Let `V` be a finite-dimensional real normed space. Every finite subgroup `H` of
`(V →L[ℝ] V)ˣ` preserves some inner product: a symmetric bilinear form `B` with `0 < B v v` for
every `v ≠ 0` and `H ≤ B.isometryUnits`. -/
theorem Subgroup.exists_isSymm_le_isometryUnits_of_finite (H : Subgroup (V →L[ℝ] V)ˣ) [Finite H] :
    ∃ B : LinearMap.BilinForm ℝ V, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      H ≤ B.isometryUnits :=
  H.exists_isSymm_le_isometryUnits_of_isCompact (Set.toFinite _).isCompact

/-- **Invariant inner products and compact closure.** Let `V` be a finite-dimensional real normed
space and `H` a subgroup of `(V →L[ℝ] V)ˣ`. Then `V` has an `H`-invariant inner product (a
symmetric bilinear form `B` with `0 < B v v` for every `v ≠ 0` and `H ≤ B.isometryUnits`, that is,
`B (h x) (h y) = B x y` for all `h ∈ H` and `x, y ∈ V`) if and only if the closure of `H` in
`(V →L[ℝ] V)ˣ` is compact. -/
theorem Subgroup.exists_isSymm_le_isometryUnits_iff_isCompact_closure
    (H : Subgroup (V →L[ℝ] V)ˣ) :
    (∃ B : LinearMap.BilinForm ℝ V, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      H ≤ B.isometryUnits) ↔
      IsCompact (_root_.closure (H : Set (V →L[ℝ] V)ˣ)) :=
  ⟨fun ⟨B, _, hpos, hinv⟩ => B.isCompact_closure_of_le_isometryUnits hpos hinv,
    H.exists_isSymm_le_isometryUnits_of_isCompact_closure⟩

/-- **Invariant inner products and compact closure in `End(V)`.** Let `V` be a finite-dimensional
real normed space and `H` a subgroup of `(V →L[ℝ] V)ˣ`. Then `V` has an `H`-invariant inner product
(a symmetric bilinear form `B` with `0 < B v v` for every `v ≠ 0` and `H ≤ B.isometryUnits`) if and
only if the closure in `V →L[ℝ] V` of the set of operators in `H` is compact. -/
theorem Subgroup.exists_isSymm_le_isometryUnits_iff_isCompact_closure_image_val
    (H : Subgroup (V →L[ℝ] V)ˣ) :
    (∃ B : LinearMap.BilinForm ℝ V, B.IsSymm ∧ (∀ v, v ≠ 0 → 0 < B v v) ∧
      H ≤ B.isometryUnits) ↔
      IsCompact (_root_.closure (Units.val '' (H : Set (V →L[ℝ] V)ˣ))) := by
  rw [H.exists_isSymm_le_isometryUnits_iff_isCompact_closure,
    H.isCompact_closure_iff_isCompact_closure_image_val]

end Invariant
