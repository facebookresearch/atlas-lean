/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatSubalgebraDescent

/-!
# Images of descended subalgebras

Taking an algebra-homomorphism image commutes with scalar extension. Over a faithfully
flat coefficient algebra, the image of a descended subalgebra therefore descends, and
its contraction is the image of the original contraction.
-/

@[expose] public section

open scoped TensorProduct

namespace Subalgebra

variable {R A A' B : Type*} [CommRing R] [Ring A] [Algebra R A]
  [Ring A'] [Algebra R A'] [CommRing B] [Algebra R B]

local notation "tensorMap" => Algebra.TensorProduct.map (AlgHom.id B B)

/-- The image of a scalar-extended subalgebra under the tensor of `f` is the scalar
extension of its image under `f`. -/
theorem map_baseChange_tensor (V : Subalgebra R A) (f : A →ₐ[R] A') :
    (V.baseChange B).map (tensorMap f) = (V.map f).baseChange B := by
  let g := tensorMap (f.subalgebraMap V)
  have hg : Function.Surjective g :=
    Algebra.TensorProduct.map_surjective (AlgHom.id B B) (f.subalgebraMap V)
      Function.surjective_id (f.subalgebraMap_surjective V)
  have h : (tensorMap f).comp (tensorMap V.val) =
      (tensorMap (V.map f).val).comp g := by
    rw [← Algebra.TensorProduct.map_id_comp, ← Algebra.TensorProduct.map_id_comp]
    rfl
  simp only [Subalgebra.baseChange, ← AlgHom.range_comp, h]
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨g x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨y, rfl⟩

/-- The image of a subalgebra with agreeing double extensions again has agreeing double
extensions, under flat scalar extension. -/
theorem tensorExtend_ranges_eq_map [Module.Flat R B] (U : Subalgebra B (B ⊗[R] A))
    (f : A →ₐ[R] A') (h : (tensorExtendFirst U).range = (tensorExtendSecond U).range) :
    (tensorExtendFirst (U.map (tensorMap f))).range =
      (tensorExtendSecond (U.map (tensorMap f))).range := by
  have hmap := map_baseChange_tensor (B := B) (tensorContract U) f
  rw [tensorContract_baseChange_of_ranges_eq U h] at hmap
  rw [hmap]
  exact tensorExtend_ranges_eq_of_baseChange _

/-- Faithfully flat contraction of a descended image is the image of the contraction. -/
theorem tensorContract_map_of_ranges_eq [Module.FaithfullyFlat R B]
    (U : Subalgebra B (B ⊗[R] A)) (f : A →ₐ[R] A')
    (h : (tensorExtendFirst U).range = (tensorExtendSecond U).range) :
    tensorContract (U.map (tensorMap f)) = (tensorContract U).map f := by
  have hmap := map_baseChange_tensor (B := B) (tensorContract U) f
  rw [tensorContract_baseChange_of_ranges_eq U h] at hmap
  rw [hmap]
  ext a
  exact (mem_tensorContract _ a).trans (one_tmul_mem_tensorProduct_range_iff _ a)

/-- An algebra isomorphism preserves and reflects agreement of the two extended ranges. -/
theorem tensorExtend_ranges_eq_map_equiv_iff [Module.Flat R B]
    (U : Subalgebra B (B ⊗[R] A)) (e : A ≃ₐ[R] A') :
    (tensorExtendFirst (U.map (tensorMap e.toAlgHom))).range =
      (tensorExtendSecond (U.map (tensorMap e.toAlgHom))).range ↔
      (tensorExtendFirst U).range = (tensorExtendSecond U).range := by
  refine ⟨fun h ↦ ?_, tensorExtend_ranges_eq_map U e.toAlgHom⟩
  have h' := tensorExtend_ranges_eq_map _ e.symm.toAlgHom h
  have hcomp : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id R A :=
    AlgHom.ext e.symm_apply_apply
  rw [map_map, ← Algebra.TensorProduct.map_id_comp, hcomp, Algebra.TensorProduct.map_id,
    Subalgebra.map_id] at h'
  exact h'

end Subalgebra
