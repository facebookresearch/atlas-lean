/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.PiFiniteFactor
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# Arbitrary intersections under projective scalar extension

A free tensor factor detects tensors by finitely supported basis coordinates, so its
product comparison is injective even for an infinite basis. Injectivity passes to a
projective retract. Flat exactness then identifies the tensor image of an arbitrary
subalgebra intersection with the intersection of the individual tensor images.
-/

@[expose] public section

open scoped TensorProduct

namespace TensorProduct

variable {R ι : Type*} [CommRing R] (N : ι → Type*) [∀ i, AddCommGroup (N i)]
  [∀ i, Module R (N i)]

private theorem piRightHom_injective_finsupp (κ : Type*) :
    Function.Injective (piRightHom R R (κ →₀ R) N) := by
  classical
  let e := finsuppScalarLeft R (∀ i, N i) κ
  let eAt (i : ι) := finsuppScalarLeft R (N i) κ
  have coordinate (i : ι) (j : κ) (z : (κ →₀ R) ⊗[R] (∀ i, N i)) :
      eAt i (piRightHom R R (κ →₀ R) N z i) j = e z j i := by
    induction z using TensorProduct.inductionOn with
    | tmul s t =>
      rw [piRightHom_tmul]
      change finsuppScalarLeft R (N i) κ (s ⊗ₜ[R] t i) j =
        finsuppScalarLeft R (∀ i, N i) κ (s ⊗ₜ[R] t) j i
      rw [finsuppScalarLeft_apply_tmul_apply, finsuppScalarLeft_apply_tmul_apply]
      rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, Finsupp.add_apply, hx, hy]
  intro x y h
  apply e.injective
  ext j i
  rw [← coordinate i j, ← coordinate i j, h]

/-- The native tensor-to-product map is injective for a projective tensor factor, with
no finiteness assumption on the factor or on the product index. -/
theorem piRightHom_injective_of_projective (U : Type*) [AddCommGroup U] [Module R U]
    [Module.Projective R U] : Function.Injective (piRightHom R R U N) := by
  obtain ⟨s, hs⟩ := (Module.projective_def' (R := R) (P := U)).mp inferInstance
  have hsplit : (Finsupp.linearCombination R (id : U → U)).rTensor (∀ i, N i) ∘ₗ
      s.rTensor (∀ i, N i) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, hs, LinearMap.rTensor_id]
  have hinj : Function.Injective (s.rTensor (∀ i, N i)) :=
    Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hsplit x)
  intro x y h
  apply hinj
  apply piRightHom_injective_finsupp N U
  have natural := piRightHom_factor_naturality R N s
  exact (DFunLike.congr_fun natural x).trans
    ((congrArg (LinearMap.piMap fun i ↦ s.rTensor (N i)) h).trans
      (DFunLike.congr_fun natural y).symm)

end TensorProduct

namespace Subalgebra

variable {R B A ι : Type*} [CommRing R] [CommRing B] [Algebra R B]
  [Ring A] [Algebra R A] [Module.Projective R B]

/-- A projective coefficient algebra preserves arbitrary intersections of subalgebras,
expressed as equality of the ranges of the native tensor-algebra maps. The coefficient
algebra need not be finitely generated. -/
theorem range_tensorProduct_map_iInf_of_projective (S : ι → Subalgebra R A) :
    (Algebra.TensorProduct.map (AlgHom.id B B) (⨅ i, S i).val).range =
      ⨅ i, (Algebra.TensorProduct.map (AlgHom.id B B) (S i).val).range := by
  let Q (i : ι) := A ⧸ (S i).toSubmodule
  let q : A →ₗ[R] ∀ i, Q i := LinearMap.pi fun i ↦ (S i).toSubmodule.mkQ
  have hker : q.ker = (⨅ i, S i).toSubmodule := by
    rw [show q = LinearMap.pi (fun i ↦ (S i).toSubmodule.mkQ) from rfl,
      LinearMap.ker_pi, Algebra.iInf_toSubmodule]
    simp only [Submodule.ker_mkQ]
  let cmp := TensorProduct.piRightHom R R B Q
  have hcmp : cmp.comp (q.lTensor B) =
      LinearMap.pi fun i ↦ ((S i).toSubmodule.mkQ).lTensor B := by
    apply TensorProduct.ext'
    intro b a
    funext i
    rfl
  have hcommon : ((q.lTensor B).ker) =
      (((⨅ i, S i).toSubmodule).subtype.lTensor B).range := by
    have h := LinearMap.exact_iff.mp (Module.Flat.lTensor_exact B q.exact_subtype_ker_map)
    rwa [hker] at h
  ext z
  rw [Algebra.mem_iInf]
  change z ∈ (((⨅ i, S i).toSubmodule).subtype.lTensor B).range ↔
    ∀ i, z ∈ ((S i).toSubmodule.subtype.lTensor B).range
  simp only [← hcommon, ← lTensor_mkQ, LinearMap.mem_ker]
  have hzero : (q.lTensor B) z = 0 ↔ cmp ((q.lTensor B) z) = 0 := by
    rw [← map_zero cmp]
    exact (TensorProduct.piRightHom_injective_of_projective Q B).eq_iff.symm
  rw [hzero, ← LinearMap.comp_apply, hcmp]
  exact ⟨fun h i ↦ congrFun h i, fun h ↦ funext h⟩

end Subalgebra
