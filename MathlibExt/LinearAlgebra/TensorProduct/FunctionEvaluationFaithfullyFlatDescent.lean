/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Faithfully flat descent of joint tensor evaluation

Extend the scalar evaluation at each point and the coefficient algebra along
`R → B`. Under the distributivity isomorphism for base change of a tensor product,
each extended point map agrees with the extension of the original point map.
Joint injectivity over `B` implies joint injectivity over `R` if `B` is faithfully
flat. No comparison between a base-changed product and a product of base changes
is needed.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X : Type*} [CommRing R] (S : Subalgebra R (X → R))
variable (B W : Type*) [CommRing B] [Algebra R B] [Ring W] [Algebra R W]

/-- Evaluate the base-changed scalar function factor at `x` and leave the
base-changed coefficient factor unchanged. -/
def tensorEvalBaseChange (x : X) :
    (B ⊗[R] S) ⊗[B] (B ⊗[R] W) →ₐ[B] B ⊗[R] W :=
  (Algebra.TensorProduct.lid B (B ⊗[R] W)).toAlgHom.comp
    (Algebra.TensorProduct.map
      ((Algebra.TensorProduct.rid R B B).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id B B)
          ((Pi.evalAlgHom R (fun _ : X ↦ R) x).comp S.val)))
      (AlgHom.id B (B ⊗[R] W)))

/-- On a pure tensor in each base-changed factor, evaluation multiplies the two
new scalars and evaluates the original scalar function on the coefficient. -/
theorem tensorEvalBaseChange_tmul (x : X) (b c : B) (s : S) (w : W) :
    S.tensorEvalBaseChange B W x ((b ⊗ₜ[R] s) ⊗ₜ[B] (c ⊗ₜ[R] w)) =
      (b * c) ⊗ₜ[R] (s.val x • w) := by
  simp only [tensorEvalBaseChange, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
    AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_tmul, Algebra.TensorProduct.rid_tmul,
    AlgHom.id_apply]
  change ((s.val x • b) * c) ⊗ₜ[R] w = (b * c) ⊗ₜ[R] (s.val x • w)
  rw [Algebra.smul_mul_assoc, TensorProduct.smul_tmul]

open TensorProduct.AlgebraTensorModule in
/-- Under the native distributivity equivalence, extending an original point evaluation
sends `b ⊗ z` to `b ⊗ tensorEval x z`. -/
theorem tensorEvalBaseChange_distribBaseChange_tmul (x : X) (b : B) (z : S ⊗[R] W) :
    S.tensorEvalBaseChange B W x (distribBaseChange R B S W (b ⊗ₜ[R] z)) =
      b ⊗ₜ[R] S.tensorEval W x z := by
  induction z using TensorProduct.inductionOn with
  | tmul s w =>
    rw [distribBaseChange_tmul, S.tensorEvalBaseChange_tmul, mul_one, tensorEval_tmul]
  | add u v hu hv =>
    simp only [TensorProduct.tmul_add, map_add, hu, hv]

open TensorProduct.AlgebraTensorModule in
/-- If the extended point maps jointly separate tensors over a faithfully flat
algebra, the original point maps jointly separate tensors. -/
theorem tensorEvalPi_injective_of_faithfullyFlat [Module.FaithfullyFlat R B]
    (h : Function.Injective (AlgHom.pi (S.tensorEvalBaseChange B W))) :
    Function.Injective (S.tensorEvalPi W) := by
  intro z z' hz
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := B) (S ⊗[R] W)
  apply (distribBaseChange R B S W).injective
  apply h
  funext x
  change S.tensorEvalBaseChange B W x (distribBaseChange R B S W ((1 : B) ⊗ₜ[R] z)) =
    S.tensorEvalBaseChange B W x (distribBaseChange R B S W ((1 : B) ⊗ₜ[R] z'))
  rw [S.tensorEvalBaseChange_distribBaseChange_tmul, S.tensorEvalBaseChange_distribBaseChange_tmul]
  exact congrArg (fun w : W ↦ (1 : B) ⊗ₜ[R] w) (congrFun hz x)

end Subalgebra
