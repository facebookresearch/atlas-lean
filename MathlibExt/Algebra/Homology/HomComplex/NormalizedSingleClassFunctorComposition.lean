/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.MappedQuotientNaturality
public import Mathlib.Algebra.Homology.Additive

/-!
# Actual normalized single-source classes under functor composition

The native composition comparison for mapped complexes and the native
single-complex inverse composition law identify the twice-normalized original
class with the directly normalized composite class. This retains the actual
source comparison morphisms and the original class, without another comparison
isomorphism factory or an assumed normalization square.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

private lemma class_precomp_comp {C : Type uC} [Category.{vC} C] [Abelian C]
    {A B K L : CochainComplex C ℤ} (a : A ⟶ B) (b : B ⟶ K) (n : ℤ)
    (x : CohomologyClass K L n) :
    CohomologyClass.precompAddHom a (CohomologyClass.precompAddHom b x) =
      CohomologyClass.precompAddHom (a ≫ b) x := by
  apply (CohomologyClass.toHom_bijective _ _ _).1
  simp only [CohomologyClass.toHom_precompAddHom, Functor.map_comp, Category.assoc]

private lemma class_precomp_id {C : Type uC} [Category.{vC} C] [Abelian C]
    (K L : CochainComplex C ℤ) (n : ℤ) (x : CohomologyClass K L n) :
    CohomologyClass.precompAddHom (𝟙 K) x = x := by
  apply (CohomologyClass.toHom_bijective _ _ _).1
  simp only [CohomologyClass.toHom_precompAddHom, Functor.map_id, Category.id_comp]

private lemma class_postcomp_id {C : Type uC} [Category.{vC} C] [Abelian C]
    (K L : CochainComplex C ℤ) (n : ℤ) (x : CohomologyClass K L n) :
    CohomologyClass.postcompAddHom (𝟙 L) x = x := by
  apply (CohomologyClass.toHom_bijective _ _ _).1
  simp only [CohomologyClass.toHom_postcompAddHom, Functor.map_id, Category.comp_id]

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (Φ : C ⥤ D) [Φ.Additive] (G : D ⥤ E) [G.Additive]

private lemma native_mapped_class_comp (K L : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass K L n) :
    CohomologyClass.mapFunctorAddHom G (CohomologyClass.mapFunctorAddHom Φ x) =
      CohomologyClass.mapFunctorAddHom (Φ ⋙ G) x := by
  have h := CohomologyClass.mapFunctorAddHom_composition_comparison Φ G x
  change CohomologyClass.postcompAddHom
      (𝟙 (((Φ ⋙ G).mapHomologicalComplex (.up ℤ)).obj L))
      (CohomologyClass.mapFunctorAddHom G (CohomologyClass.mapFunctorAddHom Φ x)) =
    CohomologyClass.precompAddHom
      (𝟙 (((Φ ⋙ G).mapHomologicalComplex (.up ℤ)).obj K))
      (CohomologyClass.mapFunctorAddHom (Φ ⋙ G) x) at h
  simpa only [class_postcomp_id, class_precomp_id] using h

/-- **The actual twice-normalized mapped single class equals the direct composite class.**
Fix abelian $C,D,E$ with six independent object and Hom worlds, additive
$\Phi:C\to D$, $G:D\to E$, arbitrary original $P$, integer complex $K$,
$n\in\mathbb Z$ and $x\in H^n\operatorname{Hom}(P[0],K)$.
Let $\zeta_F=(\chi_F^{-1})^*F_*$ use the native inverse single-complex
comparison. Then $\zeta_G(\zeta_\Phi(x))=\zeta_{\Phi;G}(x)$, with the
native mapped-complex composition endpoints. The existing native composition
comparison and inverse single-complex composition law prove the equality;
no exactness, projectivity, fullness or desired square is assumed.

Source: derived here. -/
lemma normalizedSingleClass_functor_composition (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).inv.app (Φ.obj P))
        (CohomologyClass.mapFunctorAddHom G
          (CohomologyClass.precompAddHom
            ((HomologicalComplex.singleMapHomologicalComplex Φ (.up ℤ) 0).inv.app P)
            (CohomologyClass.mapFunctorAddHom Φ x))) =
      CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex (Φ ⋙ G) (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom (Φ ⋙ G) x) := by
  rw [CohomologyClass.mapFunctorAddHom_precomp, class_precomp_comp,
    ← HomologicalComplex.singleMapHomologicalComplex_comp_inv_app,
    native_mapped_class_comp]

end CochainComplex.HomComplex
