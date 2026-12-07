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

Taking an algebra-homomorphism image commutes with scalar extension and with each
of the two extensions to the double tensor algebra, without a flatness assumption.
Over a faithfully flat coefficient algebra, contraction of a descended image is the
image of the contraction.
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

local notation "doubleMap" => Algebra.TensorProduct.map (AlgHom.id R (B ⊗[R] B))

private theorem range_comp_surjective {C D E : Type*} [Semiring C] [Semiring D] [Semiring E]
    [Algebra R C] [Algebra R D] [Algebra R E] (g : C →ₐ[R] D) (h : D →ₐ[R] E)
    (hg : Function.Surjective g) : (h.comp g).range = h.range := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨g x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hg x
    exact ⟨y, rfl⟩

private theorem doubleMap_swap (f : A →ₐ[R] A') (z : (B ⊗[R] B) ⊗[R] A) :
    doubleMap f (tensorCoefficientSwap z) = tensorCoefficientSwap (doubleMap f z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul bc a =>
    induction bc using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul b c =>
      simp only [tensorCoefficientSwap_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

variable (U : Subalgebra B (B ⊗[R] A)) (f : A →ₐ[R] A')

private def imageFactor : U.restrictScalars R →ₐ[R] (U.map (tensorMap f)).restrictScalars R := by
  let mapB : U →ₐ[B] U.map (tensorMap f) := (tensorMap f).subalgebraMap U
  exact mapB.restrictScalars R

local notation "tg" => Algebra.TensorProduct.map (AlgHom.id R B) (imageFactor U f)

private theorem tensorExtendSecond_map_comm :
    (doubleMap f).comp (tensorExtendSecond U) =
      (tensorExtendSecond (U.map (tensorMap f))).comp tg := by
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b u =>
    simp only [AlgHom.comp_apply, tensorExtendSecond_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    change doubleMap f ((Algebra.TensorProduct.assoc R R R B B A).symm (b ⊗ₜ[R] (u : _))) =
      (Algebra.TensorProduct.assoc R R R B B A').symm (b ⊗ₜ[R] tensorMap f (u : _))
    generalize (u : B ⊗[R] A) = x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul c a =>
      simp only [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply]

private theorem tensorExtendFirst_map_comm :
    (doubleMap f).comp (tensorExtendFirst U) =
      (tensorExtendFirst (U.map (tensorMap f))).comp tg := by
  apply AlgHom.ext
  intro z
  have h := AlgHom.congr_fun (tensorExtendSecond_map_comm U f) z
  simp only [AlgHom.comp_apply] at h ⊢
  rw [tensorExtendFirst_apply, tensorExtendFirst_apply, doubleMap_swap, h]

private theorem tensor_subalgebraMap_surjective : Function.Surjective tg :=
  Algebra.TensorProduct.map_surjective (AlgHom.id R B) (imageFactor U f)
    Function.surjective_id ((tensorMap f).subalgebraMap_surjective U)

/-- The second extended range of an image is the image of the original second extended
range under the native map on the double tensor algebra. -/
theorem tensorExtendSecond_range_map :
    (tensorExtendSecond (U.map (tensorMap f))).range =
      (tensorExtendSecond U).range.map (doubleMap f) := by
  rw [← AlgHom.range_comp, tensorExtendSecond_map_comm U f]
  exact (range_comp_surjective _ _ (tensor_subalgebraMap_surjective U f)).symm

/-- The first extended range of an image is the image of the original first extended
range under the native map on the double tensor algebra. -/
theorem tensorExtendFirst_range_map :
    (tensorExtendFirst (U.map (tensorMap f))).range =
      (tensorExtendFirst U).range.map (doubleMap f) := by
  rw [← AlgHom.range_comp, tensorExtendFirst_map_comm U f]
  exact (range_comp_surjective _ _ (tensor_subalgebraMap_surjective U f)).symm

/-- The image of a subalgebra with agreeing double extensions again has agreeing double
extensions. -/
theorem tensorExtend_ranges_eq_map
    (h : (tensorExtendFirst U).range = (tensorExtendSecond U).range) :
    (tensorExtendFirst (U.map (tensorMap f))).range =
      (tensorExtendSecond (U.map (tensorMap f))).range := by
  rw [tensorExtendFirst_range_map, tensorExtendSecond_range_map, h]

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
theorem tensorExtend_ranges_eq_map_equiv_iff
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
