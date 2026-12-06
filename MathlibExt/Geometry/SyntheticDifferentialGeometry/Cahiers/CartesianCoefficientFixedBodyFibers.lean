/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianCoefficientFixedMaps

/-!
# Body fibers of coefficient-fixed Cartesian maps

Augmenting a coefficient-fixed map gives ordinary pullback along the smooth body extracted
from its augmented coordinates. Over a specified smooth body, the coordinate tuples differ
from the ordinary pulled-back coordinates by elements of the tensor augmentation ideal.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {b m : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W]
variable (α : W →ₐ[ℝ] ℝ)

private theorem augment_tmul {d : ℕ} (f : S(d)) (w : W) :
    familyAugmentation α d (f ⊗ₜ[ℝ] w) = α w • f := by
  apply Subtype.ext
  funext x
  rw [familyAugmentation_apply, Subalgebra.tensorEval_tmul, map_smul]
  exact mul_comm _ _

/-- The augmentation after a coefficient-fixed map is pullback along the body of its
coordinate tuple after augmenting the source tensor. The coefficient basis and bound are
used to read the tuple via the fixed-map classifier. -/
theorem familyAugmentation_comp_coefficientFixedMap [Finite ι] (basis : Module.Basis ι ℝ W)
    (k : ℕ) (hk : RingHom.ker α.toRingHom ^ (k + 1) = ⊥) (φ : CoefficientFixedMap m b W) :
    let u := coefficientFixedCoordinateEquiv basis α k hk φ
    (familyAugmentation α b).comp φ.val =
      (smoothPullback (familyBody α u) (contDiff_familyBody α u)).comp
        (familyAugmentation α m) := by
  intro u
  let g := familyBody α u
  let gstar := smoothPullback g (contDiff_familyBody α u)
  let ins : S(m) →ₐ[ℝ] F(m, W) := Algebra.TensorProduct.includeLeft
  have hφ : ((familyAugmentation α b).comp φ.val).comp ins = gstar := by
    apply AlgHom.ext
    intro f
    apply Subtype.ext
    funext x
    let ev (y : E(b)) : S(b) →ₐ[ℝ] ℝ :=
      (Pi.evalAlgHom ℝ (fun _ : E(b) ↦ ℝ) y).comp S(b).val
    let ev' : S(m) →ₐ[ℝ] ℝ :=
      (Pi.evalAlgHom ℝ (fun _ : E(m) ↦ ℝ) (g x)).comp S(m).val
    let ψ := (ev x).comp (((familyAugmentation α b).comp φ.val).comp ins)
    have hzero : RingHom.ker (AlgHom.id ℝ ℝ).toRingHom ^ (0 + 1) = ⊥ := by
      rw [zero_add, pow_one, ← RingHom.injective_iff_ker_eq_bot]
      exact Function.injective_id
    have hψ : ψ = evaluateAugmented (AlgHom.id ℝ ℝ) 0 (fun i ↦ g x i) hzero := by
      apply evaluateAugmented_unique
      intro i
      change (familyAugmentation α b (φ.val (increment (0 : E(m)) i ⊗ₜ[ℝ] (1 : W)))).val x = _
      rw [← coefficientFixedCoordinateEquiv_apply basis α k hk φ i]
      change (familyAugmentation α b (u i)).val x = familyBody α u x i
      rw [familyBody_apply, familyAugmentation_apply]
    have hev : ev' = evaluateAugmented (AlgHom.id ℝ ℝ) 0 (fun i ↦ g x i) hzero := by
      apply evaluateAugmented_unique
      intro i
      change (g x - 0) i = g x i
      rw [sub_zero]
    rw [show (gstar f).val x = ev' f from smoothPullback_apply _ _ _ _]
    exact AlgHom.congr_fun (hψ.trans hev.symm) f
  apply Algebra.TensorProduct.ext'
  intro f w
  have hcoeff : φ.val ((1 : S(m)) ⊗ₜ[ℝ] w) = (1 : S(b)) ⊗ₜ[ℝ] w :=
    AlgHom.congr_fun φ.property w
  have hleft : familyAugmentation α b (φ.val (f ⊗ₜ[ℝ] (1 : W))) = gstar f :=
    AlgHom.congr_fun hφ f
  change familyAugmentation α b (φ.val (f ⊗ₜ[ℝ] w)) = gstar (familyAugmentation α m (f ⊗ₜ[ℝ] w))
  calc
    familyAugmentation α b (φ.val (f ⊗ₜ[ℝ] w)) = gstar f * (α w • 1) := by
      rw [show f ⊗ₜ[ℝ] w = (f ⊗ₜ[ℝ] (1 : W)) * ((1 : S(m)) ⊗ₜ[ℝ] w) by
          simp [Algebra.TensorProduct.tmul_mul_tmul], map_mul, map_mul, hleft, hcoeff, augment_tmul]
    _ = gstar (familyAugmentation α m (f ⊗ₜ[ℝ] w)) := by
      rw [augment_tmul, map_smul, Algebra.smul_def, Algebra.smul_def, mul_one, mul_comm]

variable (g : E(b) → E(m)) (hg : ContDiff ℝ ∞ g)

/-- The coefficient-fixed maps over a specified ordinary smooth pullback, expressed by the
commuting square with the source and target augmentations. -/
abbrev CoefficientFixedBodyFiber :=
  {φ : CoefficientFixedMap m b W //
    (familyAugmentation α b).comp φ.val = (smoothPullback g hg).comp (familyAugmentation α m)}

private def ordinaryCoordinate (i : Fin m) : F(b, W) :=
  smoothPullback g hg (increment (0 : E(m)) i) ⊗ₜ[ℝ] (1 : W)

private local instance tensorCommRing (d : ℕ) : CommRing F(d, W) :=
  Algebra.TensorProduct.instCommRing

variable [Finite ι] (basis : Module.Basis ι ℝ W)
variable (k : ℕ) (hk : RingHom.ker α.toRingHom ^ (k + 1) = ⊥)

/-- Over a fixed smooth body, the coordinate differences from the ordinary pullback are
freely specified in the actual tensor augmentation ideal. Add those offsets back and apply
extended Taylor evaluation to obtain the inverse map. -/
def coefficientFixedBodyFiberEquiv :
    CoefficientFixedBodyFiber α g hg ≃
      (Fin m → RingHom.ker (familyAugmentation α b).toRingHom) where
  toFun φ i := ⟨coefficientFixedCoordinateEquiv basis α k hk φ.val i - ordinaryCoordinate g hg i,
    by
      have h := AlgHom.congr_fun φ.property (increment (0 : E(m)) i ⊗ₜ[ℝ] (1 : W))
      change familyAugmentation α b (φ.val.val _) =
        smoothPullback g hg (familyAugmentation α m _) at h
      simp only [augment_tmul, map_one, one_smul] at h
      change familyAugmentation α b (_ - _) = 0
      rw [map_sub, coefficientFixedCoordinateEquiv_apply, h, ordinaryCoordinate, augment_tmul,
        map_one, one_smul, sub_self]⟩
  invFun t := by
    let e := coefficientFixedCoordinateEquiv (b := b) (m := m) basis α k hk
    let u : Fin m → F(b, W) := fun i ↦ ordinaryCoordinate g hg i + (t i).val
    have hu : familyBody α u = g := by
      funext x
      apply WithLp.ofLp_injective 2
      funext i
      have ht : familyAugmentation α b (t i).val = 0 := (t i).property
      rw [familyBody_apply, ← familyAugmentation_apply]
      simp only [u, map_add, ht, add_zero, ordinaryCoordinate, augment_tmul, map_one,
        one_smul, smoothPullback_apply]
      change (g x - 0) i = g x i
      rw [sub_zero]
    refine ⟨e.symm u, ?_⟩
    have hs := familyAugmentation_comp_coefficientFixedMap α basis k hk (e.symm u)
    change (familyAugmentation α b).comp (e.symm u).val =
      (smoothPullback (familyBody α (e (e.symm u))) (contDiff_familyBody α (e (e.symm u)))).comp
        (familyAugmentation α m) at hs
    rw [e.apply_symm_apply] at hs
    have he : smoothPullback (familyBody α u) (contDiff_familyBody α u) = smoothPullback g hg := by
      apply AlgHom.ext
      intro f
      apply Subtype.ext
      funext x
      simp only [smoothPullback_apply, hu]
    exact hs.trans (congrArg (fun p ↦ p.comp (familyAugmentation α m)) he)
  left_inv φ := by
    apply Subtype.ext
    apply (coefficientFixedCoordinateEquiv basis α k hk).injective
    rw [Equiv.apply_symm_apply]
    funext i
    let c := coefficientFixedCoordinateEquiv basis α k hk φ.val i
    change ordinaryCoordinate g hg i + (c - ordinaryCoordinate g hg i) = c
    rw [add_comm, sub_add_cancel]
  right_inv t := by
    funext i
    apply Subtype.ext
    change coefficientFixedCoordinateEquiv basis α k hk
        ((coefficientFixedCoordinateEquiv basis α k hk).symm
          (fun j ↦ ordinaryCoordinate g hg j + (t j).val)) i - ordinaryCoordinate g hg i = _
    rw [Equiv.apply_symm_apply, add_sub_cancel_left]

/-- The forward map subtracts the ordinary pulled-back coordinate from the actual map value. -/
theorem coefficientFixedBodyFiberEquiv_apply_val (φ : CoefficientFixedBodyFiber α g hg)
    (i : Fin m) : (coefficientFixedBodyFiberEquiv α g hg basis k hk φ i).val =
      φ.val.val (increment (0 : E(m)) i ⊗ₜ[ℝ] (1 : W)) -
        (smoothPullback g hg (increment (0 : E(m)) i) ⊗ₜ[ℝ] (1 : W)) := by
  change coefficientFixedCoordinateEquiv basis α k hk φ.val i - ordinaryCoordinate g hg i = _
  rw [coefficientFixedCoordinateEquiv_apply]
  rfl

/-- The inverse uses extended evaluation on the ordinary coordinates plus the kernel offsets. -/
theorem coefficientFixedBodyFiberEquiv_symm_val
    (t : Fin m → RingHom.ker (familyAugmentation α b).toRingHom) :
    ((coefficientFixedBodyFiberEquiv α g hg basis k hk).symm t).val.val =
      evaluateFamilyTensor basis α k hk
        (fun i ↦ (smoothPullback g hg (increment (0 : E(m)) i) ⊗ₜ[ℝ] (1 : W)) + (t i).val) := by
  change ((coefficientFixedCoordinateEquiv basis α k hk).symm
    (fun i ↦ ordinaryCoordinate g hg i + (t i).val)).val = _
  rw [coefficientFixedCoordinateEquiv_symm_val]
  rfl

end SyntheticDifferentialGeometry.Cahiers
