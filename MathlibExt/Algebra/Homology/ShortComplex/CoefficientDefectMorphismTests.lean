/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectObjectNaturality

/-!
# Exact native morphism tests for actual one-zero coefficient defects

Let C,D be abelian with independent universes, F,G : C ⥤ D preserve zero
morphisms, τ : F ⟶ G and S : ShortComplex C be actually exact. For S.f=0,
the constructed incoming-defect object charts identify the actual defect map
with the native kernel.map of τ's square on S.g. For S.g=0 the outgoing
charts identify it with the native cokernel.map of τ's square on S.f.

Zero, monomorphism, epimorphism and isomorphism tests therefore agree for
these actual maps. No coefficient exactness, component invertibility or
preserved source diagram is assumed. Products are diagrammatic.

Source: actual coefficient-defect object naturality and native isomorphism factors.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

private lemma actualObjectTests
    {X Y X' Y' : D} (i : X ≅ X') (j : Y ≅ Y') (a : X ⟶ Y) (b : X' ⟶ Y')
    (h : a ≫ j.hom = i.hom ≫ b) :
    (a = 0 ↔ b = 0) ∧ (Mono a ↔ Mono b) ∧ (Epi a ↔ Epi b) ∧ (IsIso a ↔ IsIso b) := by
  have ha : a = i.hom ≫ b ≫ j.inv := by
    apply (cancel_mono j.hom).1
    rw [h]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hb : b = i.inv ≫ a ≫ j.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      (congrArg (fun x => i.inv ≫ x) h).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      rw [hb, h]
      simp
    · intro h
      rw [ha, h]
      simp
  · constructor
    · intro h
      letI : Mono a := h
      rw [hb]
      infer_instance
    · intro h
      letI : Mono b := h
      rw [ha]
      infer_instance
  · constructor
    · intro h
      letI : Epi a := h
      rw [hb]
      infer_instance
    · intro h
      letI : Epi b := h
      rw [ha]
      infer_instance
  · constructor
    · intro h
      letI : IsIso a := h
      rw [hb]
      infer_instance
    · intro h
      letI : IsIso b := h
      rw [ha]
      infer_instance

/-- **All four incoming-defect tests are the actual mapped-arrow kernel tests.**

For C,D,F,G,τ and actual S.Exact with S.f=0, let kτ be the native kernel.map
of τ's square on S.g. The actual incoming-defect map satisfies
\[
 D_L(\tau)=0\iff k_\tau=0,\quad
 \mathrm{Mono}(D_L\tau)\iff\mathrm{Mono}(k_\tau),\quad
 \mathrm{Epi}(D_L\tau)\iff\mathrm{Epi}(k_\tau),\quad
 \mathrm{IsIso}(D_L\tau)\iff\mathrm{IsIso}(k_\tau).
\]
The two object isomorphisms are constructed from the actual original zero comparison.

Source: incomingCoefficientDefectTargetIso_coefficient_naturality. -/
lemma incomingCoefficientDefectMap_native_tests
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) :
    let k := kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
    (incomingCoefficientDefectMap S τ = 0 ↔ k = 0) ∧
      (Mono (incomingCoefficientDefectMap S τ) ↔ Mono k) ∧
      (Epi (incomingCoefficientDefectMap S τ) ↔ Epi k) ∧
      (IsIso (incomingCoefficientDefectMap S τ) ↔ IsIso k) :=
  actualObjectTests (incomingCoefficientDefectTargetIso S F hS hf)
    (incomingCoefficientDefectTargetIso S G hS hf) (incomingCoefficientDefectMap S τ)
    (kernel.map (F.map S.g) (G.map S.g) (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g))
    (incomingCoefficientDefectTargetIso_coefficient_naturality S τ hS hf)

/-- **All four outgoing-defect tests are the actual mapped-arrow cokernel tests.**

For the same abelian categories and zero-preserving coefficients, with actual
S.Exact and S.g=0, let qτ be the native cokernel.map of τ's square on S.f. Then
\[
 D_R(\tau)=0\iff q_\tau=0,\quad
 \mathrm{Mono}(D_R\tau)\iff\mathrm{Mono}(q_\tau),\quad
 \mathrm{Epi}(D_R\tau)\iff\mathrm{Epi}(q_\tau),\quad
 \mathrm{IsIso}(D_R\tau)\iff\mathrm{IsIso}(q_\tau).
\]
No coefficient-image projectivity or functor exactness is supplied.

Source: outgoingCoefficientDefectSourceIso_coefficient_naturality. -/
lemma outgoingCoefficientDefectMap_native_tests
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) :
    let q := cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
    (outgoingCoefficientDefectMap S τ = 0 ↔ q = 0) ∧
      (Mono (outgoingCoefficientDefectMap S τ) ↔ Mono q) ∧
      (Epi (outgoingCoefficientDefectMap S τ) ↔ Epi q) ∧
      (IsIso (outgoingCoefficientDefectMap S τ) ↔ IsIso q) :=
  actualObjectTests (outgoingCoefficientDefectSourceIso S F hS hg)
    (outgoingCoefficientDefectSourceIso S G hS hg) (outgoingCoefficientDefectMap S τ)
    (cokernel.map (F.map S.f) (G.map S.f) (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f))
    (outgoingCoefficientDefectSourceIso_coefficient_naturality S τ hS hg)

end CategoryTheory.ShortComplex

