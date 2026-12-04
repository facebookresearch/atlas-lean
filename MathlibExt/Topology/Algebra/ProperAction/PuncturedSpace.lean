/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv
public import Mathlib.Algebra.Ring.Subring.Units
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.ProperAction.Basic

import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The scalar action on a punctured normed space

Let `E` be a normed space over a normed field `𝕜`. Mathlib lets the units `𝕜ˣ` act on the nonzero
vectors `{x : E // x ≠ 0}` by scalar multiplication (through `Units.nonZeroSubMul`). This file
shows:

* the action is continuous (`Units.continuousSMul_nonZero`), and it is proper when `𝕜` is a proper
  metric space, for instance `ℝ`, `ℂ` or `ℚ_[p]` (`Units.properSMul_nonZero`). In particular its
  orbit space is Hausdorff, by Mathlib's `t2Space_quotient_mulAction_of_properSMul`;
* its orbit relation is the setoid `projectivizationSetoid 𝕜 E` defining Mathlib's projective space
  `ℙ 𝕜 E`, when `𝕜` is a division ring (`projectivizationSetoid_eq_orbitRel`);
* for `𝕜 = ℝ`, the positive units `Units.posSubgroup ℝ` form a closed subgroup
  (`Units.isClosed_posSubgroup_real`), so they also act properly, and the orbit space of their
  action is homeomorphic to the unit sphere of `E`, the orbit of `x` corresponding to `‖x‖⁻¹ • x`
  (`posSubgroupOrbitRelQuotientHomeomorphSphere`).

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Examples C.18 and C.19 (properness of
  the scalar actions of `ℝˣ` and `ℂˣ` on punctured spaces).
* The properness proof is adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Metric Topology MulOpposite

/-- The orbit relation of the units of a division ring `K` on the nonzero vectors of a `K`-module
`V` is the setoid whose quotient is the projective space `ℙ K V`. -/
theorem projectivizationSetoid_eq_orbitRel (K V : Type*) [DivisionRing K] [AddCommGroup V]
    [Module K V] : projectivizationSetoid K V = MulAction.orbitRel Kˣ {v : V // v ≠ 0} :=
  Setoid.ext fun v w => (Units.orbitRel_nonZero_iff K V v w).symm

namespace Units

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The scalar action of `𝕜ˣ` on the nonzero vectors of a normed space over `𝕜` is continuous. -/
instance continuousSMul_nonZero : ContinuousSMul 𝕜ˣ {x : E // x ≠ 0} where
  continuous_smul := by
    refine Continuous.subtype_mk ?_ _
    exact (Units.continuous_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)

/-- The set of units `u` with `‖u‖ ≤ a` and `‖u⁻¹‖ ≤ b` is compact, when `𝕜` is a proper metric
space. -/
private theorem isCompact_units_norm_le [ProperSpace 𝕜] (a b : ℝ) :
    IsCompact {u : 𝕜ˣ | ‖(u : 𝕜)‖ ≤ a ∧ ‖((u⁻¹ : 𝕜ˣ) : 𝕜)‖ ≤ b} := by
  have h : IsCompact (closedBall (0 : 𝕜) a ×ˢ (unop ⁻¹' closedBall (0 : 𝕜) b)) :=
    (isCompact_closedBall 0 a).prod
      ((opHomeomorph.isCompact_preimage (s := unop ⁻¹' closedBall (0 : 𝕜) b)).mp
        (isCompact_closedBall 0 b))
  convert (Units.isClosedEmbedding_embedProduct (α := 𝕜)).isCompact_preimage h using 1
  ext u
  simp [Units.embedProduct]

/-- **The scalar action on a punctured space is proper.** If `𝕜` is a normed field that is a
proper metric space (for instance `ℝ` or `ℂ`) and `E` a normed space over `𝕜`, the action of `𝕜ˣ`
on the nonzero vectors of `E` by scalar multiplication is proper. -/
instance properSMul_nonZero [ProperSpace 𝕜] : ProperSMul 𝕜ˣ {x : E // x ≠ 0} where
  isProperMap_smul_pair := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨by fun_prop, fun K hK => ?_⟩
    -- the norms of the two coordinates and their inverses are bounded on `K`
    have hn : ContinuousOn (fun x : {x : E // x ≠ 0} => ‖(x : E)‖) univ := by fun_prop
    have hninv : ContinuousOn (fun x : {x : E // x ≠ 0} => ‖(x : E)‖⁻¹) univ :=
      ContinuousOn.inv₀ hn fun x _ => norm_ne_zero_iff.2 x.2
    obtain ⟨A, hA⟩ := (hK.image continuous_fst).exists_bound_of_continuousOn
      (hn.mono (subset_univ _))
    obtain ⟨A', hA'⟩ := (hK.image continuous_fst).exists_bound_of_continuousOn
      (hninv.mono (subset_univ _))
    obtain ⟨B, hB⟩ := (hK.image continuous_snd).exists_bound_of_continuousOn
      (hn.mono (subset_univ _))
    obtain ⟨B', hB'⟩ := (hK.image continuous_snd).exists_bound_of_continuousOn
      (hninv.mono (subset_univ _))
    refine ((isCompact_units_norm_le (A * B') (B * A')).prod
      (hK.image continuous_snd)).of_isClosed_subset (hK.isClosed.preimage (by fun_prop)) ?_
    rintro ⟨u, x⟩ hux
    have h1 : u • x ∈ Prod.fst '' K := ⟨_, hux, rfl⟩
    have h2 : x ∈ Prod.snd '' K := ⟨_, hux, rfl⟩
    have hx0 : ‖(x : E)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    have hux0 : ‖(u : 𝕜)‖ ≠ 0 := norm_ne_zero_iff.2 u.ne_zero
    have e1 : ‖((u • x : {x : E // x ≠ 0}) : E)‖ = ‖(u : 𝕜)‖ * ‖(x : E)‖ := by
      rw [Units.smul_coe, Units.smul_def, norm_smul]
    have bA := hA _ h1
    have bA' := hA' _ h1
    have bB := hB _ h2
    have bB' := hB' _ h2
    simp only [Real.norm_eq_abs, abs_norm, abs_inv, abs_mul, e1] at bA bA' bB bB'
    refine ⟨⟨?_, ?_⟩, h2⟩
    · calc ‖(u : 𝕜)‖ = (‖(u : 𝕜)‖ * ‖(x : E)‖) * ‖(x : E)‖⁻¹ := by field_simp
        _ ≤ A * B' := mul_le_mul bA bB' (by positivity)
          ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans bA)
    · rw [Units.val_inv_eq_inv_val, norm_inv]
      calc ‖(u : 𝕜)‖⁻¹ = ‖(x : E)‖ * (‖(u : 𝕜)‖ * ‖(x : E)‖)⁻¹ := by field_simp
        _ ≤ B * A' := mul_le_mul bB bA' (by positivity) ((norm_nonneg _).trans bB)

end Units

/-! ### The positive real scalars -/

/-- The positive units of `ℝ` form a closed subset of `ℝˣ`. -/
instance Units.isClosed_posSubgroup_real :
    IsClosed ((Units.posSubgroup ℝ : Subgroup ℝˣ) : Set ℝˣ) := by
  have : ((Units.posSubgroup ℝ : Subgroup ℝˣ) : Set ℝˣ) = {u : ℝˣ | 0 ≤ (u : ℝ)} := by
    ext u
    simp only [SetLike.mem_coe, Units.mem_posSubgroup, mem_ofPred_eq]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h (Ne.symm u.ne_zero)⟩
  rw [this]
  exact isClosed_le continuous_const Units.continuous_val

/-! ### The sphere as a quotient by the positive scalars -/

section Sphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem homeomorphUnitSphereProd_fst_smul (g : Units.posSubgroup ℝ)
    (x : {x : E // x ≠ 0}) :
    (homeomorphUnitSphereProd E ⟨(g • x : {x : E // x ≠ 0}), (g • x).2⟩).1 =
      (homeomorphUnitSphereProd E ⟨x, x.2⟩).1 := by
  obtain ⟨g, hg⟩ := g
  have hg' : (0 : ℝ) < g := (Units.mem_posSubgroup g).1 hg
  apply Subtype.ext
  simp only [homeomorphUnitSphereProd_apply_fst_coe, Subgroup.mk_smul, Units.smul_coe,
    Units.smul_def]
  rw [norm_smul, Real.norm_of_nonneg hg'.le, smul_smul]
  congr 1
  field_simp

variable (E) in
/-- **The sphere as a quotient of the punctured space.** The orbit space of the action of the
positive real scalars on the nonzero vectors of a real normed space `E` is homeomorphic to the unit
sphere of `E`: the orbit of `x` corresponds to `‖x‖⁻¹ • x` (the first component of Mathlib's
`homeomorphUnitSphereProd`), and a point `s` of the sphere to its orbit. -/
noncomputable def posSubgroupOrbitRelQuotientHomeomorphSphere :
    MulAction.orbitRel.Quotient (Units.posSubgroup ℝ) {x : E // x ≠ 0} ≃ₜ sphere (0 : E) 1 where
  toFun := Quotient.lift (fun x => (homeomorphUnitSphereProd E ⟨x, x.2⟩).1) (by
    rintro a b ⟨g, rfl⟩
    exact homeomorphUnitSphereProd_fst_smul g b)
  invFun s := Quotient.mk _ ⟨s, ne_zero_of_mem_unit_sphere s⟩
  left_inv := by
    refine Quotient.ind fun x => Quotient.sound ?_
    have hx : (0 : ℝ) < ‖(x : E)‖⁻¹ := inv_pos.2 (norm_pos_iff.2 x.2)
    refine ⟨⟨Units.mk0 _ hx.ne', (Units.mem_posSubgroup _).2 hx⟩, Subtype.ext ?_⟩
    simp [Units.smul_def]
  right_inv s := by
    apply Subtype.ext
    simp [norm_eq_of_mem_sphere s]
  continuous_toFun := by
    refine Continuous.quotient_lift ?_ _
    exact continuous_fst.comp ((homeomorphUnitSphereProd E).continuous.comp
      (continuous_subtype_val.subtype_mk _))
  continuous_invFun := continuous_quotient_mk'.comp (continuous_subtype_val.subtype_mk _)

/-- The homeomorphism `posSubgroupOrbitRelQuotientHomeomorphSphere` sends the orbit of `x` to
`‖x‖⁻¹ • x`. -/
@[simp]
theorem posSubgroupOrbitRelQuotientHomeomorphSphere_apply_mk (x : {x : E // x ≠ 0}) :
    ((posSubgroupOrbitRelQuotientHomeomorphSphere E (Quotient.mk _ x) : sphere (0 : E) 1) : E) =
      ‖(x : E)‖⁻¹ • (x : E) :=
  homeomorphUnitSphereProd_apply_fst_coe E ⟨x, x.2⟩

/-- The inverse of `posSubgroupOrbitRelQuotientHomeomorphSphere` sends a point `s` of the sphere
to its orbit. -/
@[simp]
theorem posSubgroupOrbitRelQuotientHomeomorphSphere_symm_apply (s : sphere (0 : E) 1) :
    (posSubgroupOrbitRelQuotientHomeomorphSphere E).symm s =
      Quotient.mk _ ⟨(s : E), ne_zero_of_mem_unit_sphere s⟩ :=
  rfl

end Sphere
