/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.DifferentialFormAlgebraNaturality.Raw

/-!
# Surjectivity and joint functoriality of coefficient-form projections

For a commutative k-algebra A and a compatible coefficient module M, the unscaled
word projection M ⊗_k A^{⊗n} → M ⊗_A ∧^n Ω_{A/k} is surjective. Universal differentials
span Ω over A; their exterior words span every exterior power, and coefficients absorb
the A-scalars. Neither flatness nor rationality is required.

Consequently, the existing form maps for jointly compatible algebra and coefficient
maps satisfy identity and composition on all forms, with independent carrier universes.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open Set

universe uk uA uB uC uM uN uP

namespace ModuleCat.Algebra.Hochschild.Symmetric

section Surjectivity

variable (k : Type uk) [CommRing k] (A : Type uA) [CommRing A] [Algebra k A]
  (M : Type uM) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- Over arbitrary commutative k,A and a compatible coefficient module M, every coefficient
n-form has an actual coefficient-first Hochschild word preimage under the unscaled projection.
The statement includes degree zero and assumes neither flatness nor rationality. -/
theorem coefficientFormProjection_surjective (n : ℕ) :
    Function.Surjective (coefficientFormProjection k A M n) := by
  intro y
  refine TensorProduct.inductionOn y ?_ ?_
  · intro m w
    have hspan :
        Submodule.span A
          (exteriorPower.ιMulti A n ''
            {a : Fin n → KaehlerDifferential k A |
              Set.range a ⊆ Set.range (KaehlerDifferential.D k A)}) = ⊤ :=
      exteriorPower.ιMulti_span_of_span A n (KaehlerDifferential k A)
        (KaehlerDifferential.span_range_derivation k A)
    have hw : w ∈ Submodule.span A
        (exteriorPower.ιMulti A n ''
          {a : Fin n → KaehlerDifferential k A |
            Set.range a ⊆ Set.range (KaehlerDifferential.D k A)}) := by
      rw [hspan]
      exact Submodule.mem_top
    have hpre : ∀ m : M, ∃ x, coefficientFormProjection k A M n x = m ⊗ₜ[A] w := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro w ⟨a, ha, rfl⟩ m
        choose b hb using fun i : Fin n => ha (Set.mem_range_self i)
        refine ⟨m ⊗ₜ[k] PiTensorProduct.tprod k b, ?_⟩
        rw [coefficientFormProjection_tprod]
        exact congrArg (fun a => m ⊗ₜ[A] exteriorPower.ιMulti A n a) (funext hb)
      · intro m
        exact ⟨0, by rw [map_zero, TensorProduct.tmul_zero]⟩
      · intro w₁ w₂ hw₁ hw₂ h₁ h₂ m
        obtain ⟨x₁, hx₁⟩ := h₁ m
        obtain ⟨x₂, hx₂⟩ := h₂ m
        exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂, TensorProduct.tmul_add]⟩
      · intro a w hw ih m
        obtain ⟨x, hx⟩ := ih (a • m)
        exact ⟨x, hx.trans (TensorProduct.smul_tmul' a m w)⟩
    exact hpre m
  · intro y₁ y₂ h₁ h₂
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, map_add _ _ _⟩

end Surjectivity

section Identity

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {M : Type uM} [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

/-- The form map of the identity algebra and coefficient maps is the identity on all
coefficient n-forms, including degree zero. -/
@[simp]
theorem coefficientFormAlgebraLinearMap_id (n : ℕ) :
    coefficientFormAlgebraLinearMap (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
        (fun _ _ => rfl) n = LinearMap.id := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := coefficientFormProjection_surjective k A M n y
  have h := LinearMap.congr_fun
    (coefficientFormProjection_algebra (AlgHom.id k A) (LinearMap.id : M →ₗ[k] M)
      (fun _ _ => rfl) n) x
  have hid :
      ModuleCat.Algebra.Hochschild.linearMap (AlgHom.id k A).toNonUnitalAlgHom
        (LinearMap.id : M →ₗ[k] M) n = LinearMap.id :=
    ModuleCat.Algebra.Hochschild.linearMap_id n
  simpa only [LinearMap.comp_apply, hid, LinearMap.id_apply] using h

end Identity

section Composition

variable {k : Type uk} [CommRing k]
  {A : Type uA} {B : Type uB} {C : Type uC}
  [CommRing A] [CommRing B] [CommRing C] [Algebra k A] [Algebra k B] [Algebra k C]
  {M : Type uM} {N : Type uN} {P : Type uP}
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module k M] [Module k N] [Module k P] [Module A M] [Module B N] [Module C P]
  [SMulCommClass k A M] [SMulCommClass k B N] [SMulCommClass k C P]
  [IsScalarTower k A M] [IsScalarTower k B N] [IsScalarTower k C P]

/-- Joint algebra/coefficient form maps compose in their actual order.
Let g : A → B and h : B → C be unital k-algebra maps, with compatible k-linear
coefficient maps f : M → N and f' : N → P. Then G(h,f') ∘ G(g,f) =
G(h∘g,f'∘f) on every coefficient n-form. All carrier universes are independent. -/
theorem coefficientFormAlgebraLinearMap_comp
    (g : A →ₐ[k] B) (h : B →ₐ[k] C) (f : M →ₗ[k] N) (f' : N →ₗ[k] P)
    (hf : ∀ a m, f (a • m) = g a • f m)
    (hf' : ∀ b n, f' (b • n) = h b • f' n) (n : ℕ) :
    (coefficientFormAlgebraLinearMap h f' hf' n).comp
        (coefficientFormAlgebraLinearMap g f hf n) =
      coefficientFormAlgebraLinearMap (h.comp g) (f'.comp f)
        (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) n := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := coefficientFormProjection_surjective k A M n y
  have h₁ := LinearMap.congr_fun (coefficientFormProjection_algebra g f hf n) x
  have h₂ := LinearMap.congr_fun (coefficientFormProjection_algebra h f' hf' n)
    (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x)
  have h₃ := LinearMap.congr_fun
    (ModuleCat.Algebra.Hochschild.linearMap_comp g.toNonUnitalAlgHom h.toNonUnitalAlgHom
      f f' n) x
  have h₄ := LinearMap.congr_fun
    (coefficientFormProjection_algebra (h.comp g) (f'.comp f)
      (fun a m => (congrArg f' (hf a m)).trans (hf' (g a) (f m))) n) x
  change coefficientFormAlgebraLinearMap h f' hf' n
      (coefficientFormAlgebraLinearMap g f hf n (coefficientFormProjection k A M n x)) = _
  calc
    _ = coefficientFormAlgebraLinearMap h f' hf' n
        (coefficientFormProjection k B N n
          (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x)) :=
      congrArg (coefficientFormAlgebraLinearMap h f' hf' n) h₁
    _ = coefficientFormProjection k C P n
        (ModuleCat.Algebra.Hochschild.linearMap h.toNonUnitalAlgHom f' n
          (ModuleCat.Algebra.Hochschild.linearMap g.toNonUnitalAlgHom f n x)) := h₂
    _ = coefficientFormProjection k C P n
        (ModuleCat.Algebra.Hochschild.linearMap (h.comp g).toNonUnitalAlgHom
          (f'.comp f) n x) :=
      congrArg (coefficientFormProjection k C P n) h₃
    _ = _ := h₄.symm

end Composition

end ModuleCat.Algebra.Hochschild.Symmetric
