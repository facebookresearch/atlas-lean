/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianIdentityBodyAutomorphisms
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.End

/-!
# Conjugation of first-order Cartesian offsets

The thickening of a smooth Cartesian equivalence `g` is contravariant: its forward algebra
map pulls functions back along `g`. Conjugating an identity-body automorphism by that map
transports its offsets to `g x` and applies the derivative of `g.symm` there.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {d : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W]

private local instance tensorCommRing (d : ℕ) : CommRing F(d, W) :=
  Algebra.TensorProduct.instCommRing

local notation "T(" g ", " hg ")" =>
  Algebra.TensorProduct.map (smoothPullback g hg) (AlgHom.id ℝ W)

private theorem smoothPullback_comp_id {g h : E(d) → E(d)} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hl : Function.LeftInverse h g) :
    (smoothPullback g hg).comp (smoothPullback h hh) = AlgHom.id ℝ S(d) := by
  apply AlgHom.ext
  intro f
  apply Subtype.ext
  funext x
  rw [AlgHom.comp_apply, smoothPullback_apply, smoothPullback_apply, hl x, AlgHom.id_apply]

private theorem tensorPullback_comp_id {g h : E(d) → E(d)} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hl : Function.LeftInverse h g) :
    (T(g, hg)).comp T(h, hh) = AlgHom.id ℝ F(d, W) := by
  apply Algebra.TensorProduct.ext'
  intro f w
  have hf := AlgHom.congr_fun (smoothPullback_comp_id hg hh hl) f
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hf ⊢
  rw [hf]

/-- The actual coefficient-preserving thickening uses `g` for pullback and `g.symm` for its
inverse. The two smoothness assumptions are for the two directions of the same equivalence. -/
def smoothBodyTensorEquiv (g : E(d) ≃ E(d)) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ g.symm) : F(d, W) ≃ₐ[ℝ] F(d, W) :=
  AlgEquiv.ofAlgHom T(g, hg) T(g.symm, hh)
    (tensorPullback_comp_id hg hh g.left_inv) (tensorPullback_comp_id hh hg g.right_inv)

/-- The forward algebra map is the native tensor pullback. -/
@[simp]
theorem smoothBodyTensorEquiv_toAlgHom (g : E(d) ≃ E(d)) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ g.symm) :
    (smoothBodyTensorEquiv (W := W) g hg hh).toAlgHom = T(g, hg) := by rfl

/-- Inverting a thickening interchanges the two ordinary smooth maps. -/
@[simp]
theorem smoothBodyTensorEquiv_symm (g : E(d) ≃ E(d)) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ g.symm) :
    (smoothBodyTensorEquiv (W := W) g hg hh).symm = smoothBodyTensorEquiv g.symm hh hg := by
  rfl

private theorem tensorPullback_eval {g : E(d) → E(d)} (hg : ContDiff ℝ ∞ g)
    (x : E(d)) (z : F(d, W)) :
    S(d).tensorEval W x (T(g, hg) z) = S(d).tensorEval W (g x) z := by
  exact AlgHom.congr_fun (S(d).tensorEval_comp_map (smoothPullback g hg) (AlgHom.id ℝ W)
    (fun f ↦ smoothPullback_apply g hg f x)) z

variable (α : W →ₐ[ℝ] ℝ)

private theorem augment_tensorPullback {g : E(d) → E(d)} (hg : ContDiff ℝ ∞ g) (z : F(d, W)) :
    familyAugmentation α d (T(g, hg) z) = smoothPullback g hg (familyAugmentation α d z) := by
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply, tensorPullback_eval hg, smoothPullback_apply,
    familyAugmentation_apply]

variable (g : E(d) ≃ E(d)) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ g.symm)

private theorem conjugate_mem (u : F(d, W) ≃ₐ[ℝ] F(d, W)) (hu : u ∈ identityBodyAut α d) :
    MulAut.conj (smoothBodyTensorEquiv g hg hh) u ∈ identityBodyAut α d := by
  obtain ⟨hc, ha⟩ := (mem_identityBodyAut α u).mp hu
  apply (mem_identityBodyAut α _).mpr
  constructor
  · apply AlgHom.ext
    intro w
    have hw : u ((1 : S(d)) ⊗ₜ[ℝ] w) = (1 : S(d)) ⊗ₜ[ℝ] w := AlgHom.congr_fun hc w
    change T(g, hg) (u (T(g.symm, hh) ((1 : S(d)) ⊗ₜ[ℝ] w))) = _
    simp only [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, hw]
    rfl
  · apply AlgHom.ext
    intro z
    change familyAugmentation α d (T(g, hg) (u (T(g.symm, hh) z))) = familyAugmentation α d z
    have hz : familyAugmentation α d (u (T(g.symm, hh) z)) =
        familyAugmentation α d (T(g.symm, hh) z) := AlgHom.congr_fun ha _
    rw [augment_tensorPullback α hg, hz, augment_tensorPullback α hh]
    exact AlgHom.congr_fun (smoothPullback_comp_id hg hh g.left_inv) _

private theorem identityBodyAut_map_conj :
    (identityBodyAut α d).map (MulAut.conj (smoothBodyTensorEquiv g hg hh)).toMonoidHom =
      identityBodyAut α d := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact conjugate_mem α g hg hh v hv
  · intro hu
    let e : F(d, W) ≃ₐ[ℝ] F(d, W) := smoothBodyTensorEquiv g hg hh
    have hinv : e⁻¹ = smoothBodyTensorEquiv g.symm hh hg := smoothBodyTensorEquiv_symm g hg hh
    have hv := conjugate_mem α g.symm hh hg u hu
    rw [← hinv] at hv
    refine ⟨MulAut.conj e⁻¹ u, hv, ?_⟩
    change MulAut.conj e (MulAut.conj e⁻¹ u) = u
    simp [MulAut.conj_apply, mul_assoc]

/-- Native conjugation by the smooth thickening restricts to an automorphism of the
coefficient-fixed identity-body subgroup. -/
def identityBodyConj : MulAut (identityBodyAut α d) :=
  ((MulAut.conj (smoothBodyTensorEquiv g hg hh)).subgroupMap _).trans
    (MulEquiv.subgroupCongr (identityBodyAut_map_conj α g hg hh))

/-- The restricted map is literally `g⁎ * u * (g⁎)⁻¹`, with native composition order. -/
theorem identityBodyConj_val (u : identityBodyAut α d) :
    (identityBodyConj α g hg hh u).val =
      smoothBodyTensorEquiv g hg hh * u.val * (smoothBodyTensorEquiv g hg hh)⁻¹ := by
  rfl

variable [Finite ι] (basis : Module.Basis ι ℝ W)
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

/-- In additive-offset coordinates, conjugation by `g⁎` is ordinary tensor pullback along `g`
followed by multiplication by the pulled-back entries of the Jacobian of `g.symm`. -/
theorem identityBodyConj_offset_val (u : identityBodyAut α d) (i : Fin d) :
    let t := (identityBodyAutOffsetEquiv α basis hα u).toAdd
    ((identityBodyAutOffsetEquiv α basis hα (identityBodyConj α g hg hh u)).toAdd i).val =
      ∑ j : Fin d, (bodyJacobianEntry hg hh i j ⊗ₜ[ℝ] (1 : W)) * T(g, hg) (t j).val := by
  intro t
  obtain ⟨hc, ha⟩ := (mem_identityBodyAut α u.val).mp u.property
  let φ : CoefficientFixedBodyFiber α (id : E(d) → E(d)) contDiff_id :=
    ⟨⟨u.val.toAlgHom, hc⟩, by
      have hi : smoothPullback (id : E(d) → E(d)) contDiff_id = AlgHom.id ℝ S(d) := by
        apply AlgHom.ext
        intro f
        apply Subtype.ext
        funext x
        rw [smoothPullback_apply]
        rfl
      rw [hi, AlgHom.id_comp]
      exact ha⟩
  have ht (j : Fin d) : (coefficientFixedBodyFiberEquiv α id contDiff_id basis 1 hα φ j).val =
      (t j).val := by
    change _ = ((identityBodyAutOffsetEquiv α basis hα u).toAdd j).val
    rw [coefficientFixedBodyFiberEquiv_apply_val, identityBodyAutOffsetEquiv_apply_val]
    change u.val _ - (smoothPullback (id : E(d) → E(d)) contDiff_id _ ⊗ₜ[ℝ] _) = _
    congr 2
    apply Subtype.ext
    funext x
    rw [smoothPullback_apply]
    rfl
  apply S(d).tensorEval_ext basis
  intro x
  rw [identityBodyAutOffsetEquiv_apply_val, map_sub, identityBodyConj_val]
  let f := smoothPullback g.symm hh (increment (0 : E(d)) i)
  change S(d).tensorEval W x (T(g, hg) (u.val (T(g.symm, hh)
    (increment (0 : E(d)) i ⊗ₜ[ℝ] (1 : W))))) - _ = _
  rw [tensorPullback_eval hg, Algebra.TensorProduct.map_tmul, map_one]
  change S(d).tensorEval W (g x) (φ.val.val (f ⊗ₜ[ℝ] (1 : W))) - _ = _
  rw [tensorEval_coefficientFixedBodyFiber_orderOne α basis hα contDiff_id φ f (g x)]
  have hf : f.val = fun y ↦ g.symm y i := by
    funext y
    rw [show f.val y = (increment (0 : E(d)) i).val (g.symm y) from smoothPullback_apply _ _ _ _]
    change (g.symm y - 0) i = g.symm y i
    rw [sub_zero]
  have hx : (increment (0 : E(d)) i).val x = x i := by
    change (x - 0) i = x i
    rw [sub_zero]
  simp only [id_eq, hf, g.symm_apply_apply, ht, map_sum, map_mul, Subalgebra.tensorEval_tmul,
    bodyJacobianEntry_apply, tensorPullback_eval hg, hx, Algebra.smul_def, mul_one]
  abel

end SyntheticDifferentialGeometry.Cahiers
