/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.Algebra.Algebra.Subalgebra.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Tensor evaluation on two disjoint scalar function blocks

A scalar function on a sum belongs to the block subalgebra when each restriction
belongs to its prescribed scalar subalgebra. Tensoring the block algebra splits
into the two tensors over the respective blocks. Under this comparison, the
actual joint evaluation splits into the two original joint evaluations.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X Y B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  (S : Subalgebra R (X → R)) (T : Subalgebra R (Y → R))

/-- Scalar functions on the sum whose left and right restrictions lie in `S` and `T`. -/
def sumBlocks : Subalgebra R (X ⊕ Y → R) :=
  (S.prod T).comap (AlgEquiv.sumArrowEquivProdArrow X Y R R).toAlgHom

/-- Restrict a scalar function to both blocks, with inverse given by disjoint union. -/
def sumBlocksEquiv : S.sumBlocks T ≃ₐ[R] S × T where
  toFun s :=
    have hs : (fun x ↦ s.val (.inl x)) ∈ S ∧ (fun y ↦ s.val (.inr y)) ∈ T := s.property
    (⟨_, hs.1⟩, ⟨_, hs.2⟩)
  invFun p := ⟨Sum.elim p.1.val p.2.val, ⟨p.1.property, p.2.property⟩⟩
  left_inv s := Subtype.ext (funext fun i ↦ by cases i <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

/-- Split a tensor on the disjoint sum by the two block restrictions and the native
finite product comparison for tensor products. -/
def sumBlocksTensorEquiv (B : Type*) [Semiring B] [Algebra R B] :
    (S.sumBlocks T) ⊗[R] B ≃ₗ[R] (S ⊗[R] B) × (T ⊗[R] B) :=
  (S.sumBlocksEquiv T).toLinearEquiv.rTensor B ≪≫ₗ TensorProduct.prodLeft R R S T B

/-- Restricting a jointly evaluated tensor to the two blocks yields the evaluations
of the two components of the split tensor. -/
theorem tensorEvalPi_sumBlocks_eq_prod (z : (S.sumBlocks T) ⊗[R] B) :
    AlgEquiv.sumArrowEquivProdArrow X Y R B ((S.sumBlocks T).tensorEvalPi B z) =
      (S.tensorEvalPi B (S.sumBlocksTensorEquiv T B z).1,
        T.tensorEvalPi B (S.sumBlocksTensorEquiv T B z).2) := by
  induction z using TensorProduct.inductionOn with
  | tmul s b =>
    rw [sumBlocksTensorEquiv, LinearEquiv.trans_apply, LinearEquiv.rTensor_tmul,
      TensorProduct.prodLeft_tmul]
    rfl
  | add u v hu hv =>
    rw [map_add, map_add, hu, hv, map_add]
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add]

/-- The range on the disjoint sum is the product of the two ranges, viewed as a
subalgebra of functions on the sum by restriction to the blocks. -/
theorem tensorEvalPi_sumBlocks_range (B : Type*) [Semiring B] [Algebra R B] :
    ((S.sumBlocks T).tensorEvalPi B).range =
      ((S.tensorEvalPi B).range.prod (T.tensorEvalPi B).range).comap
        (AlgEquiv.sumArrowEquivProdArrow X Y R B).toAlgHom := by
  ext f
  rw [AlgHom.mem_range, Subalgebra.mem_comap, Subalgebra.mem_prod,
    AlgHom.mem_range, AlgHom.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    have h := S.tensorEvalPi_sumBlocks_eq_prod T z
    exact ⟨⟨_, (congrArg Prod.fst h).symm⟩, ⟨_, (congrArg Prod.snd h).symm⟩⟩
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    let e := S.sumBlocksTensorEquiv T B
    refine ⟨e.symm (u, v), (AlgEquiv.sumArrowEquivProdArrow X Y R B).injective ?_⟩
    rw [S.tensorEvalPi_sumBlocks_eq_prod T]
    change (S.tensorEvalPi B (e (e.symm (u, v))).1, T.tensorEvalPi B (e (e.symm (u, v))).2) = _
    rw [e.apply_symm_apply]
    exact Prod.ext hu hv

end Subalgebra
