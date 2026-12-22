/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.RingTheory.Flat.Basic

/-!
# Intersecting ranges of tensor evaluation

Tensoring by a flat coefficient module preserves the intersection of two submodules
inside the ambient tensor product. For scalar function subalgebras, joint injectivity
of the ambient evaluation transports this intersection of tensor images to an
intersection of evaluation ranges.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Submodule

variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup M] [Module R M]

/-- A common image of tensors from two submodules is represented by a tensor from their
intersection when the coefficient module is flat. -/
theorem exists_rTensor_inf_of_eq [Module.Flat R M] (P Q : Submodule R V)
    {u : P ⊗[R] M} {v : Q ⊗[R] M}
    (h : P.subtype.rTensor M u = Q.subtype.rTensor M v) :
    ∃ w : (P ⊓ Q : Submodule R V) ⊗[R] M,
      (P ⊓ Q : Submodule R V).subtype.rTensor M w = P.subtype.rTensor M u := by
  let f := Q.mkQ.comp P.subtype
  have hq : (Q.mkQ.rTensor M) (Q.subtype.rTensor M v) = 0 := by
    have hv : Q.subtype.rTensor M v ∈ (Q.mkQ.rTensor M).ker := by
      rw [rTensor_mkQ]
      exact ⟨v, rfl⟩
    exact LinearMap.mem_ker.mp hv
  have hf : f.rTensor M u = 0 := by
    change (Q.mkQ.comp P.subtype).rTensor M u = 0
    rw [LinearMap.rTensor_comp, LinearMap.comp_apply, h]
    exact hq
  obtain ⟨k, hk⟩ := (Module.Flat.rTensor_exact M f.exact_subtype_ker_map u).mp hf
  let j : f.ker →ₗ[R] (P ⊓ Q : Submodule R V) :=
    (P.subtype.comp f.ker.subtype).codRestrict (P ⊓ Q) fun a ↦ by
      refine ⟨a.val.property, ?_⟩
      have ha : Q.mkQ (a.val : V) = 0 := LinearMap.mem_ker.mp a.property
      exact (Submodule.Quotient.mk_eq_zero Q).mp ha
  refine ⟨j.rTensor M k, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  change ((P.subtype.comp f.ker.subtype).rTensor M) k = _
  rw [LinearMap.rTensor_comp, LinearMap.comp_apply, hk]

end Submodule

namespace Subalgebra

variable {R X W : Type*} [CommRing R] [Ring W] [Algebra R W]

private theorem evalPi_topEquiv_rTensor (U : Subalgebra R (X → R)) (u : U ⊗[R] W) :
    (⊤ : Subalgebra R (X → R)).tensorEvalPi W
      (((Subalgebra.topEquiv (R := R) (A := X → R)).toLinearEquiv.rTensor W).symm
        (U.val.toLinearMap.rTensor W u)) = U.tensorEvalPi W u := by
  let T : Subalgebra R (X → R) := ⊤
  let i : U →ₐ[R] T := Subalgebra.inclusion le_top
  let e := (Subalgebra.topEquiv (R := R) (A := X → R)).toLinearEquiv.rTensor W
  have he : e (Algebra.TensorProduct.map i (AlgHom.id R W) u) = U.val.toLinearMap.rTensor W u := by
    induction u using TensorProduct.inductionOn with
    | tmul s w => rfl
    | add u v hu hv => simp only [map_add, hu, hv]
  change T.tensorEvalPi W (e.symm (U.val.toLinearMap.rTensor W u)) = U.tensorEvalPi W u
  rw [← he, LinearEquiv.symm_apply_apply]
  funext x
  exact DFunLike.congr_fun (U.tensorEval_comp_map i (AlgHom.id R W) (x := x) (y := x)
    (fun _ ↦ rfl)) u

/-- If ambient simultaneous evaluation is injective and the coefficient module is flat,
the intersection of two evaluation ranges is the range from the intersected subalgebra. -/
theorem tensorEvalPi_range_inf [Module.Flat R W] (S T : Subalgebra R (X → R))
    (h : Function.Injective ((⊤ : Subalgebra R (X → R)).tensorEvalPi W)) :
    ((S ⊓ T).tensorEvalPi W).range = (S.tensorEvalPi W).range ⊓ (T.tensorEvalPi W).range := by
  let e := (Subalgebra.topEquiv (R := R) (A := X → R)).toLinearEquiv.rTensor W
  let ev := (⊤ : Subalgebra R (X → R)).tensorEvalPi W
  ext f
  constructor
  · intro hf
    obtain ⟨u, rfl⟩ := (AlgHom.mem_range _).mp hf
    have lift (U : Subalgebra R (X → R)) (hU : S ⊓ T ≤ U) :
        ((S ⊓ T).tensorEvalPi W) u ∈ (U.tensorEvalPi W).range := by
      apply (AlgHom.mem_range _).mpr
      refine ⟨Algebra.TensorProduct.map (Subalgebra.inclusion hU) (AlgHom.id R W) u, ?_⟩
      funext x
      exact DFunLike.congr_fun ((S ⊓ T).tensorEval_comp_map (Subalgebra.inclusion hU)
        (AlgHom.id R W) (x := x) (y := x) (fun _ ↦ rfl)) u
    exact ⟨lift S inf_le_left, lift T inf_le_right⟩
  · rintro ⟨hs, ht⟩
    obtain ⟨u, hu⟩ := (AlgHom.mem_range _).mp hs
    obtain ⟨v, hv⟩ := (AlgHom.mem_range _).mp ht
    have hcommon : S.val.toLinearMap.rTensor W u = T.val.toLinearMap.rTensor W v := by
      apply e.symm.injective
      apply h
      change ev (e.symm (S.val.toLinearMap.rTensor W u)) =
        ev (e.symm (T.val.toLinearMap.rTensor W v))
      exact (evalPi_topEquiv_rTensor S u).trans (hu.trans (hv.symm.trans
        (evalPi_topEquiv_rTensor T v).symm))
    obtain ⟨w, hw⟩ := Submodule.exists_rTensor_inf_of_eq S.toSubmodule T.toSubmodule hcommon
    apply (AlgHom.mem_range _).mpr
    refine ⟨w, ?_⟩
    change (S ⊓ T).val.toLinearMap.rTensor W w = S.val.toLinearMap.rTensor W u at hw
    exact (evalPi_topEquiv_rTensor (S ⊓ T) w).symm.trans
      ((congrArg (fun z ↦ ev (e.symm z)) hw).trans ((evalPi_topEquiv_rTensor S u).trans hu))

end Subalgebra
