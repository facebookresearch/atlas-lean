/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.TensorProductProductFiniteGeneration
public import Mathlib.Algebra.Module.FinitePresentation
import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Finite presentation detected by tensoring products

For modules over a commutative ring, finite presentation is equivalent to bijectivity of the
native tensor-to-product comparison for all dependent families of right modules. The exact
rows for a finite free presentation allow this to be checked on products of copies of the ring.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

universe u v w w'

variable {R : Type u} [CommRing R] {U : Type v} [AddCommGroup U] [Module R U]

private theorem scalar_rTensor_injective {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (hf : Function.Injective f) :
    Function.Injective (f.rTensor R) := by
  have he (z : V ⊗[R] R) : TensorProduct.rid R W (f.rTensor R z) =
      f (TensorProduct.rid R V z) := by
    induction z with
    | tmul x r => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  intro x y h
  apply (TensorProduct.rid R V).injective
  apply hf
  rw [← he, ← he, h]

/-- A finitely presented left module has a bijective native tensor-to-product comparison
for any dependent family of right modules. -/
theorem bijective_piRightHom_of_finitePresentation [Module.FinitePresentation R U]
    {I : Type w} (N : I → Type w') [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Function.Bijective (piRightHom R R U N) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).mpr (fun z hz ↦ ?_), surjective_piRightHom_of_finite N⟩
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R U
  let K := LinearMap.ker f
  let _ : Module.Finite R K := Module.Finite.of_fg (Module.FinitePresentation.fg_ker f hf)
  obtain ⟨x, hx⟩ := LinearMap.rTensor_surjective (∀ i, N i) hf z
  have hzero (i : I) : f.rTensor (N i) (piRightHom R R (Fin n → R) N x i) = 0 := by
    have h := LinearMap.congr_fun (piRightHom_factor_naturality R N f) x
    change piRightHom R R U N (f.rTensor (∀ i, N i) x) = _ at h
    rw [hx, hz] at h
    exact (congrFun h i).symm
  have hpre (i : I) : ∃ y : K ⊗[R] N i,
      K.subtype.rTensor (N i) y = piRightHom R R (Fin n → R) N x i :=
    ((rTensor_exact (N i) f.exact_subtype_ker_map hf) _).mp (hzero i)
  choose y hy using hpre
  obtain ⟨k, hk⟩ := surjective_piRightHom_of_finite (U := K) N y
  have hxeq : K.subtype.rTensor (∀ i, N i) k = x := by
    apply (piRightHom_finiteFree_bijective R N n).injective
    have h := LinearMap.congr_fun (piRightHom_factor_naturality R N K.subtype) k
    change piRightHom R R (Fin n → R) N (K.subtype.rTensor (∀ i, N i) k) = _ at h
    rw [h, LinearMap.comp_apply, hk]
    exact funext hy
  rw [← hx, ← hxeq]
  exact ((rTensor_exact (∀ i, N i) f.exact_subtype_ker_map hf) _).mpr ⟨k, rfl⟩

private theorem scalarTests_presented (hs : Function.Surjective
    (piRightHom R R U (fun _ : U ↦ R)))
    (hi : ∀ I : Type u, Function.Injective (piRightHom R R U (fun _ : I ↦ R))) :
    Module.FinitePresentation R U := by
  classical
  let _ := (finite_iff_surjective_piRightHom_self (R := R) (U := U)).mpr hs
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R U
  let K := LinearMap.ker f
  have hK : Function.Surjective (piRightHom R R K (fun _ : K ↦ R)) := by
    let N : K → Type u := fun _ ↦ R
    intro y
    obtain ⟨x, hx⟩ := (piRightHom_finiteFree_bijective R N n).surjective
      (fun i ↦ K.subtype.rTensor R (y i))
    have hz : f.rTensor (K → R) x = 0 := by
      apply hi K
      rw [map_zero]
      have h := LinearMap.congr_fun (piRightHom_factor_naturality R N f) x
      change piRightHom R R U N (f.rTensor (K → R) x) = _ at h
      rw [h, LinearMap.comp_apply, hx]
      funext i
      exact ((rTensor_exact R f.exact_subtype_ker_map hf) _).mpr ⟨y i, rfl⟩
    obtain ⟨k, hk⟩ := ((rTensor_exact (K → R) f.exact_subtype_ker_map hf) _).mp hz
    refine ⟨k, funext fun i ↦ ?_⟩
    apply scalar_rTensor_injective K.subtype Subtype.val_injective
    have h := LinearMap.congr_fun (piRightHom_factor_naturality R N K.subtype) k
    change piRightHom R R (Fin n → R) N (K.subtype.rTensor (K → R) k) = _ at h
    rw [hk, hx] at h
    exact (congrFun h i).symm
  have hfinite : Module.Finite R K :=
    (finite_iff_surjective_piRightHom_self (R := R) (U := K)).mpr hK
  exact Module.finitePresentation_of_surjective f hf (Module.Finite.iff_fg.mp hfinite)

private theorem bijective_piRightHom_scalar_unlift {I : Type w}
    (h : Function.Bijective (piRightHom R R U (fun _ : ULift.{w',w} I ↦ R))) :
    Function.Bijective (piRightHom R R U (fun _ : I ↦ R)) := by
  let e : (ULift.{w',w} I → R) ≃ₗ[R] (I → R) :=
    { toFun := fun f i ↦ f ⟨i⟩
      invFun := fun f i ↦ f i.down
      left_inv := by intro x; rfl
      right_inv := by intro x; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let g : (U ⊗[R] (ULift.{w',w} I → R)) ≃ₗ[R] U ⊗[R] (I → R) := e.lTensor U
  have read (z : U ⊗[R] (ULift.{w',w} I → R)) (i : I) :
      piRightHom R R U (fun _ : I ↦ R) (g z) i =
        piRightHom R R U (fun _ : ULift.{w',w} I ↦ R) z ⟨i⟩ := by
    induction z with
    | tmul x f => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  constructor
  · intro x y he
    apply g.symm.injective
    apply h.injective
    funext i
    cases i with
    | up i =>
      rw [← read, ← read, g.apply_symm_apply, g.apply_symm_apply, he]
  · intro y
    obtain ⟨z, hz⟩ := h.surjective (fun i : ULift.{w',w} I ↦ y i.down)
    exact ⟨g z, funext fun i ↦ (read z i).trans (congrFun hz ⟨i⟩)⟩

/-- Finite presentation is equivalent to bijectivity for all families in a common test
universe. It contains the underlying module and every kernel of a finite free presentation;
the finitely presented direction also works in arbitrary universes. -/
theorem finitePresentation_iff_bijective_piRightHom :
    Module.FinitePresentation R U ↔
      ∀ (I : Type (max u v)) (N : I → Type u) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)],
        Function.Bijective (piRightHom R R U N) := by
  constructor
  · intro h I N _ _
    let _ := h
    exact bijective_piRightHom_of_finitePresentation N
  · intro h
    apply scalarTests_presented
    · exact (bijective_piRightHom_scalar_unlift (h (ULift.{u,v} U) (fun _ ↦ R))).surjective
    · intro I
      exact (bijective_piRightHom_scalar_unlift (h (ULift.{v,u} I) (fun _ ↦ R))).injective

end TensorProduct
