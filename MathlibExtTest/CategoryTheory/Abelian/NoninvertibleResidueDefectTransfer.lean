/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.CoefficientDefectOneSidedTransfer
public import MathlibExtTest.CategoryTheory.Abelian.HomResidueOutgoingCoefficientDefect
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# A noninvertible residue precomposition coefficient with monic components

In ModuleCat.{0} ℤ, use the original quotient q:V₈⟶V₄ and the original
coefficient H₄=Hom(V₄,-). Native preadditiveCoyoneda defines H₈=Hom(V₈,-)
and the coefficient transformation u:H₄⟶H₈ by u_X(f)=q≫f. Every component
is monic because the actual q is epic. The component at V₈ is not epic:
lifting its identity would give an inverse of q, contradicting the original
proved nonliftability of the identity of V₄.

The actual incoming-defect map is therefore monic for every exact short
complex with incoming arrow zero, although this coefficient transformation
is noninvertible. Its component at the middle object reflects actual mapped
exactness without fullness or global exactness of the coefficient functors.
Products are diagrammatic: f≫g means g∘f.

Source: native preadditiveCoyoneda and the published original residue quotient.
-/

public section

namespace CategoryTheory.NoninvertibleResidueDefectTransfer

open CategoryTheory CategoryTheory.Limits
open HomResidueOutgoingCoefficientDefect

/-- **The order-eight Hom coefficient uses the original residue source.**

In ModuleCat.{0} ℤ, with the original V₈, define
\[
 H_8(X)=\operatorname{Hom}_{\mathbb Z}(V_8,X).
\]
The target is AddCommGrpCat.{0}, and no projectivity of V₈ is assumed.

Source: native preadditiveCoyoneda. -/
def homEightCoefficient : ModuleCat.{0} ℤ ⥤ AddCommGrpCat.{0} :=
  preadditiveCoyoneda.obj (Opposite.op residueEight)

/-- **The original quotient gives its actual noninvertible Hom coefficient map.**

For H₄=homCoefficient, H₈=homEightCoefficient and the original q:V₈⟶V₄,
\[
 u_X:\operatorname{Hom}(V_4,X)\to\operatorname{Hom}(V_8,X),\qquad u_X(f)=qf.
\]
Both functors and the natural transformation are native coyoneda data.

Source: native preadditiveCoyoneda.map applied to q.op. -/
def quotientPrecomposition : homCoefficient ⟶ homEightCoefficient :=
  preadditiveCoyoneda.map residueQuotient.op

/-- **Every actual quotient-precomposition component is monic.**

For each X:ModuleCat.{0} ℤ and the original coefficient u,
\[
 \operatorname{Mono}(u_X).
\]
Cancellation uses the original epic q, with no condition on X.

Source: native AddCommGrpCat monomorphism criterion and cancel_epi. -/
lemma quotientPrecomposition_component_mono (X : ModuleCat.{0} ℤ) :
    Mono (quotientPrecomposition.app X) := by
  apply (AddCommGrpCat.mono_iff_injective _).mpr
  change Function.Injective (fun f : residueFour ⟶ X => residueQuotient ≫ f)
  intro f g h
  exact (cancel_epi residueQuotient).1 h

/-- **The order-eight component is not epic.**

For the actual u:H₄⟶H₈ and its component at the original V₈,
\[
 \neg\operatorname{Epi}(u_{V_8}).
\]
A preimage of 1_{V₈} would split q in both directions, contrary to the
original identity-of-V₄ nonliftability theorem.

Source: native epimorphism-surjectivity and residue_identity_no_lift. -/
lemma quotientPrecomposition_eight_component_not_epi :
    ¬ Epi (quotientPrecomposition.app residueEight) := by
  intro he
  letI : Epi (quotientPrecomposition.app residueEight) := he
  obtain ⟨f, hf⟩ := (AddCommGrpCat.epi_iff_surjective _).mp he (𝟙 residueEight)
  change residueQuotient ≫ f = 𝟙 residueEight at hf
  have hright : f ≫ residueQuotient = 𝟙 residueFour := by
    apply (cancel_epi residueQuotient).1
    simp only [← Category.assoc, hf, Category.id_comp, Category.comp_id]
  exact residue_identity_no_lift ⟨f, hright⟩

/-- **The original quotient Hom coefficient is noninvertible.**

For the same actual coefficient u,
\[
 \neg\operatorname{IsIso}(u).
\]
Its non-epic V₈ component prevents a natural inverse.

Source: component isomorphisms of a natural isomorphism and the non-epic control. -/
lemma quotientPrecomposition_not_isIso : ¬ IsIso quotientPrecomposition := by
  intro h
  letI : IsIso quotientPrecomposition := h
  exact quotientPrecomposition_eight_component_not_epi inferInstance

/-- **This noninvertible coefficient still gives monic actual incoming-defect maps.**

For S:ShortComplex(ModuleCat.{0} ℤ), actual S.Exact and S.f=0,
\[
 \operatorname{Mono}(D_L(S,u)).
\]
Only the actual middle component of u enters the defect transfer theorem.

Source: quotientPrecomposition_component_mono and incomingCoefficientDefectMap_mono_of_component. -/
lemma quotientPrecomposition_incoming_defect_mono
    (S : ShortComplex (ModuleCat.{0} ℤ)) (hS : S.Exact) (hf : S.f = 0) :
    Mono (ShortComplex.incomingCoefficientDefectMap S quotientPrecomposition) := by
  letI := quotientPrecomposition_component_mono S.X₂
  exact S.incomingCoefficientDefectMap_mono_of_component quotientPrecomposition hS hf

/-- **The noninvertible coefficient reflects incoming-zero mapped exactness.**

For the same original S,hS,hf, the actual two Hom coefficient images satisfy
\[
 (S\mathrm{map}H_8).\mathrm{Exact}\Longrightarrow
   (S\mathrm{map}H_4).\mathrm{Exact}.
\]
No fullness or target-projectivity hypothesis is introduced.

Source: the actual monic component and map_exact_reflected_by_incoming_component_mono. -/
lemma quotientPrecomposition_reflects_incoming_exactness
    (S : ShortComplex (ModuleCat.{0} ℤ)) (hS : S.Exact) (hf : S.f = 0)
    (h8 : (S.map homEightCoefficient).Exact) : (S.map homCoefficient).Exact := by
  letI := quotientPrecomposition_component_mono S.X₂
  exact S.map_exact_reflected_by_incoming_component_mono quotientPrecomposition hS hf h8

end CategoryTheory.NoninvertibleResidueDefectTransfer
