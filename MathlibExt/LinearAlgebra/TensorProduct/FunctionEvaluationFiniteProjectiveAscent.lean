/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluationFaithfullyFlatDescent
public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor

/-!
# Ascent of tensor evaluation along finite projective base change

For a finite projective scalar extension, the tensor of the product of the original
coefficient modules agrees with the product of the extended coefficient modules.
The coordinates of this comparison are the actual extended evaluations. Flatness
then gives ascent of joint injectivity.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule (distribBaseChange)

namespace Subalgebra

variable {R X : Type*} [CommRing R] (S : Subalgebra R (X → R))
  (B W : Type*) [CommRing B] [Algebra R B] [Ring W] [Algebra R W]
  [Module.Finite R B] [Module.Projective R B]

/-- After applying the native distributivity equivalence, the extended point evaluation
is the corresponding coordinate of the finite-projective product comparison applied to
the base change of simultaneous evaluation. -/
theorem tensorEvalBaseChange_distribBaseChange_eq_piRightFiniteFactor
    (z : B ⊗[R] (S ⊗[R] W)) (x : X) :
    S.tensorEvalBaseChange B W x (distribBaseChange R B S W z) =
      TensorProduct.piRightFiniteFactor R (fun _ : X ↦ W) B
        ((S.tensorEvalPi W).toLinearMap.baseChange B z) x := by
  induction z using TensorProduct.inductionOn with
  | tmul b u =>
    rw [S.tensorEvalBaseChange_distribBaseChange_tmul, LinearMap.baseChange_tmul,
      TensorProduct.piRightFiniteFactor_apply, TensorProduct.piRightHom_tmul]
    rfl
  | add u v hu hv =>
    simp only [map_add, Pi.add_apply, hu, hv]

/-- If simultaneous tensor evaluation is injective, then the extended point maps
jointly separate tensors after a finite projective scalar extension. -/
theorem tensorEvalBaseChangePi_injective_of_finite_projective
    (h : Function.Injective (S.tensorEvalPi W)) :
    Function.Injective (AlgHom.pi (S.tensorEvalBaseChange B W)) := by
  let e := distribBaseChange R B S W
  let q := TensorProduct.piRightFiniteFactor R (fun _ : X ↦ W) B
  have hi : Function.Injective ((S.tensorEvalPi W).toLinearMap.baseChange B) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ h
  intro u v huv
  apply e.symm.injective
  apply hi
  apply q.injective
  funext x
  change TensorProduct.piRightFiniteFactor R (fun _ : X ↦ W) B
      ((S.tensorEvalPi W).toLinearMap.baseChange B (e.symm u)) x =
    TensorProduct.piRightFiniteFactor R (fun _ : X ↦ W) B
      ((S.tensorEvalPi W).toLinearMap.baseChange B (e.symm v)) x
  rw [← S.tensorEvalBaseChange_distribBaseChange_eq_piRightFiniteFactor,
    ← S.tensorEvalBaseChange_distribBaseChange_eq_piRightFiniteFactor]
  change S.tensorEvalBaseChange B W x (e (e.symm u)) =
    S.tensorEvalBaseChange B W x (e (e.symm v))
  rw [e.apply_symm_apply, e.apply_symm_apply]
  exact congrFun huv x

end Subalgebra
