/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectRelativeMapCriteria
public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectHomologyNaturality

/-!
# Actual coefficient homology-map isomorphisms from native relative obstructions

Let C,D be abelian with independent universes and F,G:C⥤D preserve zero
morphisms. For an actual exact one-zero short complex S and τ:F⟶G,
the native homology map of S.mapNatTrans τ is invertible exactly when
the actual incoming or outgoing coefficient-defect map is invertible.
The constructed homology-defect charts and their proved naturality
square provide this comparison.

With a monic middle component on the incoming-zero side, the criterion
is zero cokernel of the actual mapped-arrow kernel map. With an epic
middle component on the outgoing-zero side, it is zero kernel of the
actual mapped-arrow cokernel map. No equality F(H(S))=H(F(S)) is assumed.

Source: actual defect homology naturality and native isomorphism cancellation.
-/

public section

universe uC vC uD vD

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]

/-- **The incoming-zero coefficient homology map and actual defect map have
the same invertibility.**

For C,D,F,G,τ,S with actual S.Exact and S.f=0,
\[
 \operatorname{IsIso}(H(S\mathrm{mapNatTrans}\tau))
   \iff\operatorname{IsIso}(D_L(S,\tau)).
\]
The maps are compared by the constructed incoming homology-defect chart square.

Source: incomingCoefficientDefectHomologyIso_coefficient_naturality. -/
lemma incomingCoefficientHomologyMap_isIso_iff_defectMap_isIso
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) :
    IsIso (homologyMap (S.mapNatTrans τ)) ↔ IsIso (incomingCoefficientDefectMap S τ) := by
  let i := incomingCoefficientDefectHomologyIso S F hS hf
  let j := incomingCoefficientDefectHomologyIso S G hS hf
  have hn := incomingCoefficientDefectHomologyIso_coefficient_naturality S τ hS hf
  calc
    IsIso (homologyMap (S.mapNatTrans τ)) ↔
        IsIso (i.inv ≫ homologyMap (S.mapNatTrans τ)) :=
      (isIso_comp_left_iff i.inv _).symm
    _ ↔ IsIso (incomingCoefficientDefectMap S τ ≫ j.inv) := by rw [hn]
    _ ↔ IsIso (incomingCoefficientDefectMap S τ) := isIso_comp_right_iff _ j.inv

/-- **The outgoing-zero coefficient homology map and actual defect map have
the same invertibility.**

For the same categories and coefficients with actual S.Exact and S.g=0,
\[
 \operatorname{IsIso}(H(S\mathrm{mapNatTrans}\tau))
   \iff\operatorname{IsIso}(D_R(S,\tau)).
\]
The actual outgoing chart square is used in its original forward direction.

Source: outgoingCoefficientDefectHomologyIso_coefficient_naturality. -/
lemma outgoingCoefficientHomologyMap_isIso_iff_defectMap_isIso
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) :
    IsIso (homologyMap (S.mapNatTrans τ)) ↔ IsIso (outgoingCoefficientDefectMap S τ) := by
  let i := outgoingCoefficientDefectHomologyIso S F hS hg
  let j := outgoingCoefficientDefectHomologyIso S G hS hg
  have hn := outgoingCoefficientDefectHomologyIso_coefficient_naturality S τ hS hg
  calc
    IsIso (homologyMap (S.mapNatTrans τ)) ↔
        IsIso (homologyMap (S.mapNatTrans τ) ≫ j.hom) :=
      (isIso_comp_right_iff _ j.hom).symm
    _ ↔ IsIso (i.hom ≫ outgoingCoefficientDefectMap S τ) := by rw [hn]
    _ ↔ IsIso (outgoingCoefficientDefectMap S τ) := isIso_comp_left_iff i.hom _

/-- **A monic middle component tests actual incoming-zero homology invertibility
by a relative cokernel.**

For actual S.Exact,S.f=0 and Mono(τ.app S.X₂), let kτ be the native kernel.map on S.g.
\[
 \operatorname{IsIso}(H(S\mathrm{mapNatTrans}\tau))
   \iff\operatorname{IsZero}(\operatorname{coker}k_\tau).
\]
The local hypothesis concerns the original middle component, not coefficient-image homology.

Source: the actual homology-defect invertibility comparison and incoming relative criterion. -/
lemma incomingCoefficientHomologyMap_isIso_iff_relative_cokernel_isZero
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hf : S.f = 0) [Mono (τ.app S.X₂)] :
    let k := kernel.map (F.map S.g) (G.map S.g)
      (τ.app S.X₂) (τ.app S.X₃) (τ.naturality S.g)
    IsIso (homologyMap (S.mapNatTrans τ)) ↔ IsZero (cokernel k) :=
  (incomingCoefficientHomologyMap_isIso_iff_defectMap_isIso S τ hS hf).trans
    (incomingCoefficientDefectMap_isIso_iff_relative_cokernel_isZero S τ hS hf)

/-- **An epic middle component tests actual outgoing-zero homology invertibility
by a relative kernel.**

For actual S.Exact,S.g=0 and Epi(τ.app S.X₂), let qτ be the native cokernel.map on S.f.
\[
 \operatorname{IsIso}(H(S\mathrm{mapNatTrans}\tau))\iff\operatorname{IsZero}(\ker q_\tau).
\]
The criterion uses the actual original source and coefficient square.

Source: the actual homology-defect invertibility comparison and outgoing relative criterion. -/
lemma outgoingCoefficientHomologyMap_isIso_iff_relative_kernel_isZero
    (S : ShortComplex C) {F G : C ⥤ D}
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (τ : F ⟶ G)
    (hS : S.Exact) (hg : S.g = 0) [Epi (τ.app S.X₂)] :
    let q := cokernel.map (F.map S.f) (G.map S.f)
      (τ.app S.X₁) (τ.app S.X₂) (τ.naturality S.f)
    IsIso (homologyMap (S.mapNatTrans τ)) ↔ IsZero (kernel q) :=
  (outgoingCoefficientHomologyMap_isIso_iff_defectMap_isIso S τ hS hg).trans
    (outgoingCoefficientDefectMap_isIso_iff_relative_kernel_isZero S τ hS hg)

end CategoryTheory.ShortComplex
