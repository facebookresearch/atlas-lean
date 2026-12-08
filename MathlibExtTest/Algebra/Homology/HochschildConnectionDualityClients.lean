/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.HochschildDualTensorConnection
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Actual finite-projective coefficient duality with nonzero connection terms

The native rank-two polynomial module earns finite projectivity.
Its canonical coevaluation is the identity preimage and has two
nonzero derivative terms detected as (−X,0) and (X,0). They cancel
for the connection ∇(x,y)=(∂x+Xy,∂y), even though its selected
coefficient curvature is (−2Xy,0), which is nonzero. Native finite-free
trace gives ∂(X²+1)=2X and the actual curvature has trace zero here.
No reflexivity isomorphism or flatness is supplied as an input.
-/

@[expose] public noncomputable section

attribute [local instance] SMulCommClass.symm

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace MathlibExtTest.Algebra.Homology.HochschildConnectionDuality

open ModuleCat.Algebra.Hochschild
open ModuleCat.Algebra.Hochschild.Cartan
open ModuleCat.Algebra.Hochschild.Cartan.CoefficientConnection.Duality

private abbrev A := Polynomial ℤ
private abbrev X : A := Polynomial.X
private abbrev M := A × A

private def d : Derivation ℤ A A where
  toLinearMap := Polynomial.derivative
  map_one_eq_zero' := by simp
  leibniz' p q := by
    change Polynomial.derivative (p * q) = p * Polynomial.derivative q + q * Polynomial.derivative p
    rw [Polynomial.derivative_mul]
    ring

private def euler : Derivation ℤ A A := X • d

private def diagonal (D : Derivation ℤ A A) : CoefficientConnection ℤ A M D where
  map :=
    { toFun m := (D m.1, D m.2)
      map_add' m n := by ext <;> simp [map_add]
      map_smul' r m := by ext <;> simp [map_smul] }
  leibniz a m := by
    apply Prod.ext
    · change D (a * m.1) = D a * m.1 + a * D m.1
      rw [D.leibniz]
      simp only [smul_eq_mul]
      ring
    · change D (a * m.2) = D a * m.2 + a * D m.2
      rw [D.leibniz]
      simp only [smul_eq_mul]
      ring

private def potential : M →ₗ[A] M where
  toFun m := (X * m.2, 0)
  map_add' m n := by ext <;> simp [mul_add]
  map_smul' a m := by ext <;> simp [smul_eq_mul] <;> ring

private def cD : CoefficientConnection ℤ A M d :=
  CoefficientConnection.addEnd ℤ A M d (diagonal d) potential
private def cEuler : CoefficientConnection ℤ A M euler := diagonal euler

private theorem derivation_bracket : ⁅d, euler⁆ = d := by
  ext p
  change d (X * d p) - X * d (d p) = d p
  rw [d.leibniz]
  simp only [smul_eq_mul]
  have hX : d X = 1 := by simp [d]
  rw [hX]
  ring

private def chosenBracket : CoefficientConnection ℤ A M ⁅d, euler⁆ where
  map := cD.map
  leibniz a m := by rw [derivation_bracket]; exact cD.leibniz a m

private def curvature : M →ₗ[A] M :=
  CoefficientConnection.curvature ℤ A M d euler cD cEuler chosenBracket

private theorem curvature_formula (m : M) : curvature m = (-2 * X * m.2, 0) := by
  apply Prod.ext
  · change d (euler m.1) + X * euler m.2 - euler (d m.1 + X * m.2) -
        (d m.1 + X * m.2) = -2 * X * m.2
    simp only [euler, smul_apply, smul_eq_mul, d, Polynomial.derivative_mul,
      Polynomial.derivative_add, Polynomial.derivative_X]
    ring
  · change d (euler m.2) - euler (d m.2) - d m.2 = 0
    simp only [euler, smul_apply, smul_eq_mul, d, Polynomial.derivative_mul, Polynomial.derivative_X]
    ring

private def firstProjection : Module.Dual A M := LinearMap.fst A A A
private def secondProjection : Module.Dual A M := LinearMap.snd A A A
private def eOne : M := (1, 0)
private def eTwo : M := (0, 1)

private theorem explicit_coevaluation :
    coevaluation A M = firstProjection ⊗ₜ[A] eOne + secondProjection ⊗ₜ[A] eTwo := by
  apply Eq.symm
  apply coevaluation_unique
  apply LinearMap.ext
  intro m
  simp [dualTensorHom_apply, firstProjection, secondProjection, eOne, eTwo, smul_eq_mul]

private def tensorD := Induced.tensorConnection ℤ A d (Induced.dualConnection ℤ A d cD) cD

private theorem first_derivative_detected :
    dualTensorHom A M M (tensorD.map (firstProjection ⊗ₜ[A] eOne)) eTwo = (-X, 0) := by
  rw [Induced.tensorConnection_tmul, map_add, LinearMap.add_apply,
    dualTensorHom_apply, dualTensorHom_apply]
  simp [Induced.dualConnection_apply, firstProjection, eOne, eTwo, cD,
    CoefficientConnection.addEnd, diagonal, potential, d, smul_eq_mul]

private theorem second_derivative_detected :
    dualTensorHom A M M (tensorD.map (secondProjection ⊗ₜ[A] eTwo)) eTwo = (X, 0) := by
  rw [Induced.tensorConnection_tmul, map_add, LinearMap.add_apply,
    dualTensorHom_apply, dualTensorHom_apply]
  simp [Induced.dualConnection_apply, secondProjection, eOne, eTwo, cD,
    CoefficientConnection.addEnd, diagonal, potential, d, smul_eq_mul]

-- The native finite-projective hypotheses earn the actual reflexivity and tensor–Hom maps.
example (m : M) : Module.evalEquiv A M m firstProjection = m.1 := rfl

example : (Module.evalEquiv A M).symm (Induced.doubleDualMap A eTwo) = eTwo := by
  change (Module.evalEquiv A M).symm (Module.evalEquiv A M eTwo) = eTwo
  exact (Module.evalEquiv A M).symm_apply_apply _

example : CoefficientConnection.Gauge.transport ℤ A (Module.evalEquiv A M) d cD =
    Induced.dualConnection ℤ A d (Induced.dualConnection ℤ A d cD) :=
  evalEquiv_transport ℤ A d cD

example : coevaluation A M = firstProjection ⊗ₜ[A] eOne + secondProjection ⊗ₜ[A] eTwo :=
  explicit_coevaluation

example : dualTensorHom A M M (coevaluation A M) = LinearMap.id := dualTensorHom_coevaluation A M

example : dualTensorHom A M M (tensorD.map (firstProjection ⊗ₜ[A] eOne)) eTwo = (-X, 0) :=
  first_derivative_detected

example : tensorD.map (firstProjection ⊗ₜ[A] eOne) ≠ 0 := by
  intro h
  have he := congrArg (fun t => (dualTensorHom A M M t eTwo).1.eval 1) h
  rw [first_derivative_detected] at he
  norm_num at he

example : dualTensorHom A M M (tensorD.map (secondProjection ⊗ₜ[A] eTwo)) eTwo = (X, 0) :=
  second_derivative_detected

example : tensorD.map (secondProjection ⊗ₜ[A] eTwo) ≠ 0 := by
  intro h
  have he := congrArg (fun t => (dualTensorHom A M M t eTwo).1.eval 1) h
  rw [second_derivative_detected] at he
  norm_num at he

example : tensorD.map (coevaluation A M) = 0 := coevaluation_horizontal ℤ A d cD

example : curvature ≠ 0 := by
  intro h
  have he := congrArg (fun m : M => m.1.eval 1) (DFunLike.congr_fun h eTwo)
  norm_num [curvature_formula, eTwo] at he

example : CoefficientConnection.curvature ℤ A (Module.Dual A M ⊗[A] M) d euler
    (Induced.tensorConnection ℤ A d (Induced.dualConnection ℤ A d cD) cD)
    (Induced.tensorConnection ℤ A euler (Induced.dualConnection ℤ A euler cEuler) cEuler)
    (Induced.tensorConnection ℤ A ⁅d, euler⁆ (Induced.dualConnection ℤ A ⁅d, euler⁆ chosenBracket) chosenBracket)
      (coevaluation A M) = 0 := coevaluation_curvature_zero ℤ A d euler cD cEuler chosenBracket

-- Native finite-free trace is used with the actual module hypotheses, without a projective trace assumption.
private def traceExample : M →ₗ[A] M :=
  firstProjection.smulRight (X ^ 2 • eOne) + secondProjection.smulRight eTwo

private theorem trace_example_value : LinearMap.trace A M traceExample = X ^ 2 + 1 := by
  rw [traceExample, map_add, LinearMap.trace_smulRight, LinearMap.trace_smulRight]
  simp [firstProjection, secondProjection, eOne, eTwo, smul_eq_mul]

example : LinearMap.trace A M traceExample = X ^ 2 + 1 := trace_example_value

example : LinearMap.trace A M (CoefficientConnection.Gauge.endDerivative ℤ A d cD traceExample) = 2 * X := by
  rw [trace_endDerivative, trace_example_value]
  simp [d, Polynomial.derivative_X_sq, Polynomial.C_eq_natCast]

example : LinearMap.trace A M curvature = 0 := by
  have hc : curvature = secondProjection.smulRight (-2 * X • eOne) := by
    apply LinearMap.ext
    intro m
    rw [curvature_formula]
    simp [secondProjection, eOne, smul_eq_mul] <;> ring
  rw [hc, LinearMap.trace_smulRight]
  simp [secondProjection, eOne]

example : contractLeft A M (coevaluation A M) = 2 := by
  rw [explicit_coevaluation, map_add, contractLeft_apply, contractLeft_apply]
  simp [firstProjection, secondProjection, eOne, eTwo]

-- A genuine nonidentity polynomial gauge preserves the actual canonical coevaluation and curvature trace.
private def gauge : M ≃ₗ[A] M where
  toFun m := (m.1 + X * m.2, m.2)
  invFun m := (m.1 - X * m.2, m.2)
  left_inv m := by ext <;> simp
  right_inv m := by ext <;> simp
  map_add' m n := by ext <;> simp [mul_add] <;> ring
  map_smul' a m := by ext <;> simp [smul_eq_mul] <;> ring

example : gauge eTwo = (X, 1) := by simp [gauge, eTwo]

example : gauge ≠ LinearEquiv.refl A M := by
  intro h
  have he := congrArg (fun m : M => m.1.eval 1) (DFunLike.congr_fun h eTwo)
  norm_num [gauge, eTwo] at he

example : TensorProduct.map gauge.symm.toLinearMap.dualMap gauge.toLinearMap (coevaluation A M) =
    coevaluation A M := coevaluation_gauge A gauge

example : LinearMap.trace A M (CoefficientConnection.curvature ℤ A M d euler
    (CoefficientConnection.Gauge.transport ℤ A gauge d cD) (CoefficientConnection.Gauge.transport ℤ A gauge euler cEuler)
    (CoefficientConnection.Gauge.transport ℤ A gauge ⁅d, euler⁆ chosenBracket)) = LinearMap.trace A M curvature :=
  trace_curvature_gauge ℤ A gauge d euler cD cEuler chosenBracket

example : CoefficientLie.chainMap ℤ A (M →ₗ[A] M) d (Induced.homConnection ℤ A d cD cD) =
    (tensorHomChainIso ℤ A).inv ≫ CoefficientLie.chainMap ℤ A (Module.Dual A M ⊗[A] M) d tensorD ≫
      (tensorHomChainIso ℤ A).hom := tensorHomLieChainMap ℤ A d cD cD

example : CoefficientLie.chainMap ℤ A A d (regularConnection ℤ A d) ≫
    Symmetric.coefficientChainMap (AlgHom.id ℤ A) ((coevaluationMap A M).restrictScalars ℤ)
      (fun a x => (coevaluationMap A M).map_smul a x) =
      Symmetric.coefficientChainMap (AlgHom.id ℤ A) ((coevaluationMap A M).restrictScalars ℤ)
        (fun a x => (coevaluationMap A M).map_smul a x) ≫
          CoefficientLie.chainMap ℤ A (Module.Dual A M ⊗[A] M) d tensorD :=
  coevaluationLieChainMap ℤ A d cD

end MathlibExtTest.Algebra.Homology.HochschildConnectionDuality
