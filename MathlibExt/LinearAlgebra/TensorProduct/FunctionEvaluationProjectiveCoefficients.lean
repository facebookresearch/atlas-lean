/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.Algebra.Module.Projective

/-!
# Tensor evaluation with projective coefficients

Evaluation of the function factor is natural under linear maps of coefficient modules.
If the coefficient module is a linear retract of a free module, evaluation separates
tensors by separation in the free module. In particular this applies to a projective
coefficient algebra of any rank.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X : Type*} [CommSemiring R] (S : Subalgebra R (X → R))

/-- Linear evaluation of the scalar function factor, with an arbitrary coefficient module. -/
def tensorEvalLinear (M : Type*) [AddCommMonoid M] [Module R M] (x : X) : S ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap.comp (TensorProduct.map
    ((Pi.evalAlgHom R (fun _ : X ↦ R) x).comp S.val).toLinearMap LinearMap.id)

@[simp] private theorem tensorEvalLinear_tmul {M : Type*} [AddCommMonoid M] [Module R M]
    (x : X) (s : S) (m : M) : S.tensorEvalLinear M x (s ⊗ₜ[R] m) = s.val x • m := rfl

/-- Evaluating after tensoring a linear coefficient map is applying that map after evaluation. -/
theorem tensorEvalLinear_natural {M N : Type*} [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (x : X) :
    (S.tensorEvalLinear N x).comp (f.lTensor S) = f.comp (S.tensorEvalLinear M x) := by
  apply TensorProduct.ext'
  intro s m
  simp [map_smul]

variable {B : Type*} [Semiring B] [Algebra R B]

/-- For algebra coefficients, linear evaluation is the underlying map of algebra evaluation. -/
theorem tensorEvalLinear_eq_tensorEval (x : X) :
    S.tensorEvalLinear B x = (S.tensorEval B x).toLinearMap := by
  apply TensorProduct.ext'
  intro s b
  simp

private theorem tensorEvalLinear_ext {M ι : Type*} [AddCommMonoid M] [Module R M]
    (basis : Module.Basis ι R M) {z w : S ⊗[R] M}
    (h : ∀ x, S.tensorEvalLinear M x z = S.tensorEvalLinear M x w) : z = w := by
  have coord (v : S ⊗[R] M) (x : X) (i : ι) :
      ((basis.baseChange S).repr v i).val x = basis.repr (S.tensorEvalLinear M x v) i := by
    induction v using TensorProduct.inductionOn with
    | tmul f m =>
      rw [Module.Basis.baseChange_repr_tmul, tensorEvalLinear_tmul, map_smul, Finsupp.smul_apply]
      exact mul_comm _ _
    | add a b ha hb =>
      simp only [map_add, Finsupp.add_apply, Subalgebra.coe_add, Pi.add_apply, ha, hb]
  apply (basis.baseChange S).repr.injective
  apply Finsupp.ext
  intro i
  apply Subtype.ext
  funext x
  rw [coord, coord, h x]

/-- Simultaneous algebra evaluation is injective if the coefficient module is a linear
retract of a module admitting a basis, with no finiteness condition. -/
theorem tensorEvalPi_injective_of_split {M ι : Type*} [AddCommMonoid M] [Module R M]
    (basis : Module.Basis ι R M) (incl : B →ₗ[R] M) (proj : M →ₗ[R] B)
    (split : proj.comp incl = LinearMap.id) : Function.Injective (S.tensorEvalPi B) := by
  intro z w h
  have hi : incl.lTensor S z = incl.lTensor S w := by
    apply S.tensorEvalLinear_ext basis
    intro x
    have hn := S.tensorEvalLinear_natural incl x
    have hz := LinearMap.congr_fun hn z
    have hw := LinearMap.congr_fun hn w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, S.tensorEvalLinear_eq_tensorEval] at hz hw
    exact hz.trans ((congrArg incl (congrFun h x)).trans hw.symm)
  have hs : (proj.lTensor S).comp (incl.lTensor S) = LinearMap.id := by
    rw [← LinearMap.lTensor_comp, split, LinearMap.lTensor_id]
  have hp := congrArg (proj.lTensor S) hi
  change ((proj.lTensor S).comp (incl.lTensor S)) z =
    ((proj.lTensor S).comp (incl.lTensor S)) w at hp
  simpa only [hs, LinearMap.id_apply] using hp

/-- Simultaneous tensor evaluation is injective when the coefficient algebra is projective
as a module over the base semiring. -/
theorem tensorEvalPi_injective_of_projective [Module.Projective R B] :
    Function.Injective (S.tensorEvalPi B) := by
  obtain ⟨M, _, _, _, incl, proj, split⟩ := Module.Projective.iff_split.mp
    (inferInstance : Module.Projective R B)
  exact S.tensorEvalPi_injective_of_split (Module.Free.chooseBasis R M) incl proj split

end Subalgebra
