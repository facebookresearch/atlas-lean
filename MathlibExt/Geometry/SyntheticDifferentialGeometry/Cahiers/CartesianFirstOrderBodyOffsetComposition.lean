/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.Geometry.SyntheticDifferentialGeometry.Cahiers.CartesianCoefficientFixedBodyFibers

/-!
# First-order composition of Cartesian body offsets

When the coefficient augmentation ideal is square-zero, Taylor evaluation on a body fiber
has only its value and first derivative terms. A composite offset is the sum of the derivative
of the outer body on the inner offset and the transported outer offset.
-/

public section

noncomputable section

open scoped ContDiff TensorProduct
open ContDiffTaylor MvPolynomial

namespace SyntheticDifferentialGeometry.Cahiers

local notation "E(" d ")" => EuclideanSpace ℝ (Fin d)
local notation "S(" d ")" => smoothFunctions E(d)
local notation "F(" d ", " W ")" => S(d) ⊗[ℝ] W

variable {b m n : ℕ} {W ι : Type*} [CommRing W] [Algebra ℝ W] [Finite ι]
variable (α : W →ₐ[ℝ] ℝ) (basis : Module.Basis ι ℝ W)
variable (hα : RingHom.ker α.toRingHom ^ (1 + 1) = ⊥)

private theorem aeval_polynomial_one (f : E(m) → ℝ) (y : E(m)) (v : Fin m → W) :
    aeval v (polynomial 1 f y) = algebraMap ℝ W (f y) +
      ∑ j : Fin m, fderiv ℝ f y (EuclideanSpace.single j 1) • v j := by
  simp only [polynomial, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    map_add, homogeneous, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  simp only [diagonalPolynomial, map_sum, map_mul, aeval_C, aeval_X,
    Finset.univ_eq_empty, Finset.prod_empty, mul_one, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, Fin.prod_univ_one, Algebra.smul_def]
  rw [Fintype.sum_unique]
  congr 1
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin m))
  intro u
  rfl

variable {g : E(b) → E(m)} {h : E(m) → E(n)}
variable (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)

/-- The native composite of two coefficient-fixed maps is over the composite of their bodies. -/
def coefficientFixedBodyFiberComp (φ : CoefficientFixedBodyFiber α g hg)
    (ψ : CoefficientFixedBodyFiber α h hh) :
    CoefficientFixedBodyFiber α (h ∘ g) (hh.comp hg) := by
  refine ⟨⟨φ.val.val.comp ψ.val.val, ?_⟩, ?_⟩
  · rw [AlgHom.comp_assoc, ψ.val.property, φ.val.property]
  · change (familyAugmentation α b).comp (φ.val.val.comp ψ.val.val) = _
    rw [← AlgHom.comp_assoc, φ.property, AlgHom.comp_assoc, ψ.property, ← AlgHom.comp_assoc]
    congr 1
    apply AlgHom.ext
    intro f
    apply Subtype.ext
    funext x
    simp only [AlgHom.comp_apply, smoothPullback_apply, Function.comp_apply]

/-- The underlying algebra homomorphism of body-fiber composition is native composition. -/
@[simp]
theorem coefficientFixedBodyFiberComp_val (φ : CoefficientFixedBodyFiber α g hg)
    (ψ : CoefficientFixedBodyFiber α h hh) :
    (coefficientFixedBodyFiberComp α hg hh φ ψ).val.val = φ.val.val.comp ψ.val.val := by rfl

private theorem eval_ordinary (f : S(m)) (x : E(b)) :
    S(b).tensorEval W x (smoothPullback g hg f ⊗ₜ[ℝ] (1 : W)) =
      algebraMap ℝ W (f.val (g x)) := by
  rw [Subalgebra.tensorEval_tmul, smoothPullback_apply, Algebra.algebraMap_eq_smul_one]

/-- Pointwise on a body fiber, the actual image of a smooth function is its body value
plus the first derivative, extended in the coordinates to the coefficient algebra. -/
theorem tensorEval_coefficientFixedBodyFiber_orderOne (φ : CoefficientFixedBodyFiber α g hg)
    (f : S(m)) (x : E(b)) :
    let t := coefficientFixedBodyFiberEquiv α g hg basis 1 hα φ
    S(b).tensorEval W x (φ.val.val (f ⊗ₜ[ℝ] (1 : W))) =
      algebraMap ℝ W (f.val (g x)) +
        ∑ j : Fin m, fderiv ℝ f.val (g x) (EuclideanSpace.single j 1) •
          S(b).tensorEval W x (t j).val := by
  intro t
  let e := coefficientFixedBodyFiberEquiv α g hg basis 1 hα
  let u : Fin m → F(b, W) := fun j ↦
    (smoothPullback g hg (increment (0 : E(m)) j) ⊗ₜ[ℝ] (1 : W)) + (t j).val
  have hp : φ.val.val = evaluateFamilyTensor basis α 1 hα u := by
    have hp := coefficientFixedBodyFiberEquiv_symm_val α g hg basis 1 hα t
    change ((e.symm (e φ)).val.val) = evaluateFamilyTensor basis α 1 hα u at hp
    rwa [e.symm_apply_apply] at hp
  have hu (j : Fin m) : S(b).tensorEval W x (u j) =
      algebraMap ℝ W (g x j) + S(b).tensorEval W x (t j).val := by
    simp only [u, map_add, eval_ordinary hg]
    change algebraMap ℝ W ((g x - 0) j) + _ = _
    rw [sub_zero]
  have hz (j : Fin m) : α (S(b).tensorEval W x (t j).val) = 0 := by
    rw [← familyAugmentation_apply]
    have ht : familyAugmentation α b (t j).val = 0 := (t j).property
    rw [ht]
    rfl
  have ha (j : Fin m) : α (S(b).tensorEval W x (u j)) = g x j := by
    rw [hu, map_add, AlgHom.commutes, hz, add_zero]
    rfl
  have hbody : WithLp.toLp 2 (fun j ↦ α (S(b).tensorEval W x (u j))) = g x := by
    apply WithLp.ofLp_injective 2
    funext j
    exact ha j
  rw [hp, evaluateFamilyTensor_tmul, ← Algebra.TensorProduct.one_def, mul_one]
  have he := AlgHom.congr_fun (tensorEval_comp_evaluateFamily basis α 1 hα u x) f
  rw [AlgHom.comp_apply, evaluateAugmented_apply, hbody] at he
  rw [he]
  simp_rw [ha, hu, add_sub_cancel_left]
  exact aeval_polynomial_one f.val (g x) _

private local instance tensorCommRing (d : ℕ) : CommRing F(d, W) :=
  Algebra.TensorProduct.instCommRing

/-- In each output coordinate, the offset of the actual composite is the Jacobian of the
outer body applied to the inner offsets plus the outer offset pulled back by the inner
formal map. The equality is evaluated at an arbitrary parameter point. -/
theorem tensorEval_coefficientFixedBodyFiberComp_orderOne
    (φ : CoefficientFixedBodyFiber α g hg) (ψ : CoefficientFixedBodyFiber α h hh)
    (x : E(b)) (i : Fin n) :
    let inner := coefficientFixedBodyFiberEquiv α g hg basis 1 hα φ
    let outer := coefficientFixedBodyFiberEquiv α h hh basis 1 hα ψ
    let χ := coefficientFixedBodyFiberComp α hg hh φ ψ
    S(b).tensorEval W x
        (coefficientFixedBodyFiberEquiv α (h ∘ g) (hh.comp hg) basis 1 hα χ i).val =
      (∑ j : Fin m, fderiv ℝ (fun y ↦ h y i) (g x) (EuclideanSpace.single j 1) •
        S(b).tensorEval W x (inner j).val) + S(b).tensorEval W x (φ.val.val (outer i).val) := by
  intro inner outer χ
  let f := smoothPullback h hh (increment (0 : E(n)) i)
  have hf : f.val = fun y ↦ h y i := by
    funext y
    rw [show f.val y = (increment (0 : E(n)) i).val (h y) from smoothPullback_apply _ _ _ _]
    change (h y - 0) i = h y i
    rw [sub_zero]
  have hψ : ψ.val.val (increment (0 : E(n)) i ⊗ₜ[ℝ] (1 : W)) =
      (f ⊗ₜ[ℝ] (1 : W)) + (outer i).val := by
    have hp := coefficientFixedBodyFiberEquiv_apply_val α h hh basis 1 hα ψ i
    change (outer i).val = ψ.val.val _ - (f ⊗ₜ[ℝ] (1 : W)) at hp
    rw [hp, add_comm, sub_add_cancel]
  have hbody : (smoothPullback (h ∘ g) (hh.comp hg) (increment (0 : E(n)) i)).val x =
      f.val (g x) := by
    rw [smoothPullback_apply, hf]
    change (h (g x) - 0) i = h (g x) i
    rw [sub_zero]
  rw [coefficientFixedBodyFiberEquiv_apply_val, map_sub, Subalgebra.tensorEval_tmul,
    ← Algebra.algebraMap_eq_smul_one, hbody]
  change S(b).tensorEval W x (φ.val.val (ψ.val.val _)) - _ = _
  rw [hψ, map_add, map_add, tensorEval_coefficientFixedBodyFiber_orderOne α basis hα hg φ f x]
  change (_ + (∑ j : Fin m, fderiv ℝ f.val (g x) (EuclideanSpace.single j 1) •
      S(b).tensorEval W x (inner j).val) + _) - _ = _
  rw [hf]
  abel

/-- The smooth Jacobian entry of the outer body, pulled back along the inner body. -/
def bodyJacobianEntry (i : Fin n) (j : Fin m) : S(b) :=
  ⟨fun x ↦ fderiv ℝ (fun y ↦ h y i) (g x) (EuclideanSpace.single j 1), by
    have hs : ContDiff ℝ ∞ (fun y ↦ h y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hh
    have hd : ContDiff ℝ ∞ (fderiv ℝ (fun y ↦ h y i)) :=
      hs.fderiv_right (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.comp (hd.comp hg)⟩

/-- Pointwise evaluation of the smooth pulled-back Jacobian entry. -/
@[simp]
theorem bodyJacobianEntry_apply (i : Fin n) (j : Fin m) (x : E(b)) :
    (bodyJacobianEntry hg hh i j).val x =
      fderiv ℝ (fun y ↦ h y i) (g x) (EuclideanSpace.single j 1) := by rfl

/-- The first-order composition formula holds in the tensor algebra itself. The pulled-back
Jacobian entries multiply the respective inner offsets; the inner formal map transports the
outer offset. -/
theorem coefficientFixedBodyFiberComp_orderOne
    (φ : CoefficientFixedBodyFiber α g hg) (ψ : CoefficientFixedBodyFiber α h hh) (i : Fin n) :
    let inner := coefficientFixedBodyFiberEquiv α g hg basis 1 hα φ
    let outer := coefficientFixedBodyFiberEquiv α h hh basis 1 hα ψ
    let χ := coefficientFixedBodyFiberComp α hg hh φ ψ
    (coefficientFixedBodyFiberEquiv α (h ∘ g) (hh.comp hg) basis 1 hα χ i).val =
      (∑ j : Fin m, (bodyJacobianEntry hg hh i j ⊗ₜ[ℝ] (1 : W)) * (inner j).val) +
        φ.val.val (outer i).val := by
  intro inner outer χ
  apply S(b).tensorEval_ext basis
  intro x
  rw [tensorEval_coefficientFixedBodyFiberComp_orderOne α basis hα hg hh φ ψ]
  simp only [map_add, map_sum, map_mul, Subalgebra.tensorEval_tmul, bodyJacobianEntry_apply,
    Algebra.smul_def, mul_one, inner, outer]

end SyntheticDifferentialGeometry.Cahiers
