/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomologyNaturality

/-!
# Identity and noninvertible coefficient composition on actual one-zero defects

Let C,D be abelian with independent universes, F,G,J : C ⥤ D preserve zero
morphisms and S : ShortComplex C be actually exact. For an incoming-zero or
outgoing-zero source, the actual defect homology models transport native
homology-map identity and composition to the defect maps.

No coefficient transformation is assumed invertible and no preserved kernel
or cokernel diagram is supplied. The ordering of τ : F ⟶ G and υ : G ⟶ J
is retained in the native ShortComplex maps and in the actual defect maps.
Products are diagrammatic.

Source: actual coefficient-defect homology naturality and native homologyMap_id/comp.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

private lemma actualMapNatTrans_id
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms] :
    S.mapNatTrans (𝟙 F) = 𝟙 (S.map F) := by
  apply hom_ext <;> rfl

private lemma actualMapNatTrans_comp
    (S : ShortComplex C) {F G J : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [J.PreservesZeroMorphisms]
    (τ : F ⟶ G) (υ : G ⟶ J) : S.mapNatTrans τ ≫ S.mapNatTrans υ = S.mapNatTrans (τ ≫ υ) := by
  apply hom_ext <;> rfl

/-- **The actual incoming-defect coefficient identity is the native defect-object identity.**

For C,D,F,S with actual S.Exact and S.f=0,
\[
 D_L(1_F)=1_{D_L(S,F)}.
\]
The identity is determined by the constructed actual homology model.

Source: incoming defect naturality and native homology-map identity. -/
lemma incomingCoefficientDefectMap_id
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hf : S.f = 0) : incomingCoefficientDefectMap S (𝟙 F) = 𝟙 _ := by
  apply (cancel_mono (incomingCoefficientDefectHomologyIso S F hS hf).inv).1
  rw [incomingCoefficientDefectHomologyIso_coefficient_naturality S (𝟙 F) hS hf,
    actualMapNatTrans_id, homologyMap_id, Category.comp_id, Category.id_comp]

/-- **The actual outgoing-defect coefficient identity is the native defect-object identity.**

For the same abelian categories and zero-preserving F, with actual S.Exact and S.g=0,
\[
 D_R(1_F)=1_{D_R(S,F)}.
\]
The original native homology comparison determines the coefficient identity.

Source: outgoing defect naturality and native homology-map identity. -/
lemma outgoingCoefficientDefectMap_id
    (S : ShortComplex C) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hS : S.Exact) (hg : S.g = 0) : outgoingCoefficientDefectMap S (𝟙 F) = 𝟙 _ := by
  apply (cancel_epi (outgoingCoefficientDefectHomologyIso S F hS hg).hom).1
  rw [← outgoingCoefficientDefectHomologyIso_coefficient_naturality S (𝟙 F) hS hg,
    actualMapNatTrans_id, homologyMap_id, Category.id_comp, Category.comp_id]

/-- **Two actual incoming-defect coefficient maps compose in the original noninvertible order.**

For C,D,S with actual S.Exact and S.f=0, zero-preserving F,G,J and
τ : F ⟶ G,υ : G ⟶ J,
\[
 D_L(\tau)\,D_L(\upsilon)=D_L(\tau\upsilon).
\]
No comparison or coefficient map is assumed invertible.

Source: actual incoming defect naturality and native homology-map composition. -/
lemma incomingCoefficientDefectMap_comp
    (S : ShortComplex C) {F G J : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [J.PreservesZeroMorphisms]
    (τ : F ⟶ G) (υ : G ⟶ J) (hS : S.Exact) (hf : S.f = 0) :
    incomingCoefficientDefectMap S τ ≫ incomingCoefficientDefectMap S υ =
      incomingCoefficientDefectMap S (τ ≫ υ) := by
  apply (cancel_mono (incomingCoefficientDefectHomologyIso S J hS hf).inv).1
  calc
    _ = ((incomingCoefficientDefectHomologyIso S F hS hf).inv ≫
        homologyMap (S.mapNatTrans τ)) ≫ homologyMap (S.mapNatTrans υ) := by
      rw [Category.assoc, incomingCoefficientDefectHomologyIso_coefficient_naturality S υ hS hf,
        ← Category.assoc, incomingCoefficientDefectHomologyIso_coefficient_naturality S τ hS hf]
    _ = (incomingCoefficientDefectHomologyIso S F hS hf).inv ≫
        homologyMap (S.mapNatTrans (τ ≫ υ)) := by
      rw [Category.assoc, ← homologyMap_comp, actualMapNatTrans_comp]
    _ = _ := (incomingCoefficientDefectHomologyIso_coefficient_naturality
      S (τ ≫ υ) hS hf).symm

/-- **Two actual outgoing-defect coefficient maps compose in the original noninvertible order.**

For the same abelian categories and coefficients, with actual S.Exact and S.g=0,
\[
 D_R(\tau)\,D_R(\upsilon)=D_R(\tau\upsilon).
\]
The native maps are those of the original cokernel-comparison kernels.

Source: actual outgoing defect naturality and native homology-map composition. -/
lemma outgoingCoefficientDefectMap_comp
    (S : ShortComplex C) {F G J : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] [J.PreservesZeroMorphisms]
    (τ : F ⟶ G) (υ : G ⟶ J) (hS : S.Exact) (hg : S.g = 0) :
    outgoingCoefficientDefectMap S τ ≫ outgoingCoefficientDefectMap S υ =
      outgoingCoefficientDefectMap S (τ ≫ υ) := by
  apply (cancel_epi (outgoingCoefficientDefectHomologyIso S F hS hg).hom).1
  calc
    _ = (homologyMap (S.mapNatTrans τ) ≫ homologyMap (S.mapNatTrans υ)) ≫
        (outgoingCoefficientDefectHomologyIso S J hS hg).hom := by
      rw [← Category.assoc, ← outgoingCoefficientDefectHomologyIso_coefficient_naturality S τ hS hg,
        Category.assoc, ← outgoingCoefficientDefectHomologyIso_coefficient_naturality S υ hS hg,
        ← Category.assoc]
    _ = homologyMap (S.mapNatTrans (τ ≫ υ)) ≫
        (outgoingCoefficientDefectHomologyIso S J hS hg).hom := by
      rw [← homologyMap_comp, actualMapNatTrans_comp]
    _ = _ := outgoingCoefficientDefectHomologyIso_coefficient_naturality
      S (τ ≫ υ) hS hg

end CategoryTheory.ShortComplex

