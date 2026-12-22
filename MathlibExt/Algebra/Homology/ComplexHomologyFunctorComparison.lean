/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Functorial homology comparisons on original complexes

The native short-complex homology comparison gives a natural isomorphism
on homological complexes of arbitrary shape. Both directions retain original
homology maps. Coefficient transformations are read on the original homology
objects, including compositions of noninvertible transformations.

The same comparison preserves homology vanishing and reflects it for a
faithful functor. No complex replacement or selected homology model is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uD vD uI

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] [Abelian D]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    {I : Type uI} (c : ComplexShape I) (i : I)

/-- **Original complex homology comparison.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
H_i\circ F_c \simeq F\circ H_i.
\]

Source: derived here.
-/
def complexHomologyFunctorIso :
    F.mapHomologicalComplex c ⋙ homologyFunctor D c i ≅
      homologyFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc i).mapHomologyIso F)
    (fun f => ShortComplex.mapHomologyIso_hom_naturality
      ((shortComplexFunctor C c i).map f) F)

/-- **Forward native homology component.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
\epsilon_F(K)_{\rm hom}=\operatorname{mapHomologyIso}(K.{\rm sc}_i,F)_{\rm hom}.
\]

Here \(K\) is an original \(c\)-complex and \(K.{\rm sc}_i\) its native three-term short complex.

Source: derived here.
-/
@[simp]
theorem complexHomologyFunctorIso_hom_app (K : HomologicalComplex C c) :
    (complexHomologyFunctorIso F c i).hom.app K =
      ((K.sc i).mapHomologyIso F).hom := rfl

/-- **Inverse native homology component.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
\epsilon_F(K)^{-1}=\operatorname{mapHomologyIso}(K.{\rm sc}_i,F)^{-1}.
\]

Here \(K.{\rm sc}_i\) is the native short complex of the original \(c\)-complex \(K\).

Source: derived here.
-/
@[simp]
theorem complexHomologyFunctorIso_inv_app (K : HomologicalComplex C c) :
    (complexHomologyFunctorIso F c i).inv.app K =
      ((K.sc i).mapHomologyIso F).inv := rfl

/-- **Forward homology naturality.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
\epsilon_F(L)\circ H_i(F_cf)=F(H_if)\circ\epsilon_F(K).
\]

Let \(f:K\to L\) be an original complex morphism.

Source: derived here.
-/
@[reassoc]
theorem complexHomologyFunctorIso_hom_naturality
    {K L : HomologicalComplex C c} (f : K ⟶ L) :
    homologyMap ((F.mapHomologicalComplex c).map f) i ≫
        (complexHomologyFunctorIso F c i).hom.app L =
      (complexHomologyFunctorIso F c i).hom.app K ≫ F.map (homologyMap f i) :=
  (complexHomologyFunctorIso F c i).hom.naturality f

/-- **Inverse homology naturality.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
\epsilon_F(L)^{-1}\circ F(H_if)=H_i(F_cf)\circ\epsilon_F(K)^{-1}.
\]

Let \(f:K\to L\) be an original complex morphism.

Source: derived here.
-/
@[reassoc]
theorem complexHomologyFunctorIso_inv_naturality
    {K L : HomologicalComplex C c} (f : K ⟶ L) :
    F.map (homologyMap f i) ≫ (complexHomologyFunctorIso F c i).inv.app L =
      (complexHomologyFunctorIso F c i).inv.app K ≫
        homologyMap ((F.mapHomologicalComplex c).map f) i :=
  (complexHomologyFunctorIso F c i).inv.naturality f

/-- **Original coefficient homology map.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
H_i(\tau_K)=\epsilon_G(K)^{-1}\circ\tau_{H_iK}\circ\epsilon_F(K).
\]

Let \(G:C\to D\) also be additive and preserve homology, and \(\tau:F\to G\); \(\tau_K:F_cK\to
G_cK\) is its termwise component.

Source: derived here.
-/
theorem complexHomologyFunctorIso_coefficient_map
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i =
      (complexHomologyFunctorIso F c i).hom.app K ≫ τ.app (K.homology i) ≫
        (complexHomologyFunctorIso G c i).inv.app K :=
  ShortComplex.homologyMap_mapNatTrans (K.sc i) τ

/-- **Inverse coefficient homology chart.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
\tau_{H_iK}=\epsilon_G(K)\circ H_i(\tau_K)\circ\epsilon_F(K)^{-1}.
\]

Let \(G\) have the same properties as \(F\), and \(\tau:F\to G\); \(\tau_K\) denotes its original
termwise complex component.

Source: derived here.
-/
theorem complexHomologyFunctorIso_coefficient_inv
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    τ.app (K.homology i) =
      (complexHomologyFunctorIso F c i).inv.app K ≫
        homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) i ≫
        (complexHomologyFunctorIso G c i).hom.app K :=
  NatTrans.app_homology τ (K.sc i)

/-- **Composed original coefficient maps.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
H_i((\sigma\circ\tau)_K)=\epsilon_H(K)^{-1}\circ(\sigma_{H_iK}\circ\tau_{H_iK})\circ\epsilon_F(K).
\]

Let \(G,H:C\to D\) be additive and preserve homology, \(\tau:F\to G\), and \(\sigma:G\to H\).

Source: derived here.
-/
theorem complexHomologyFunctorIso_coefficient_comp
    {G H : C ⥤ D} [G.Additive] [H.Additive]
    [G.PreservesHomology] [H.PreservesHomology]
    (τ : F ⟶ G) (σ : G ⟶ H) (K : HomologicalComplex C c) :
    homologyMap ((NatTrans.mapHomologicalComplex (τ ≫ σ) c).app K) i =
      (complexHomologyFunctorIso F c i).hom.app K ≫
        (τ.app (K.homology i) ≫ σ.app (K.homology i)) ≫
        (complexHomologyFunctorIso H c i).inv.app K := by
  simpa only [NatTrans.comp_app] using
    complexHomologyFunctorIso_coefficient_map F c i (τ ≫ σ) K

/-- **Coefficient naturality on original homology.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
\tau_{H_iL}\circ F(H_if)=G(H_if)\circ\tau_{H_iK}.
\]

Let \(G\) have the same properties as \(F\), \(\tau:F\to G\), and \(f:K\to L\).

Source: derived here.
-/
@[reassoc]
theorem complexHomologyFunctorIso_coefficient_naturality
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    {K L : HomologicalComplex C c} (f : K ⟶ L) :
    F.map (homologyMap f i) ≫ τ.app (L.homology i) =
      τ.app (K.homology i) ≫ G.map (homologyMap f i) :=
  τ.naturality (homologyMap f i)

/-- **Original homology coefficient square.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
\tau_{H_iL}\circ\epsilon_F(L)\circ H_i(F_cf)=G(H_if)\circ\tau_{H_iK}\circ\epsilon_F(K).
\]

Let \(G\) have the same properties as \(F\), \(\tau:F\to G\), and \(f:K\to L\).

Source: derived here.
-/
@[reassoc]
theorem complexHomologyFunctorIso_coefficient_square
    {G : C ⥤ D} [G.Additive] [G.PreservesHomology] (τ : F ⟶ G)
    {K L : HomologicalComplex C c} (f : K ⟶ L) :
    homologyMap ((F.mapHomologicalComplex c).map f) i ≫
        (complexHomologyFunctorIso F c i).hom.app L ≫ τ.app (L.homology i) =
      (complexHomologyFunctorIso F c i).hom.app K ≫
        τ.app (K.homology i) ≫ G.map (homologyMap f i) := by
  rw [complexHomologyFunctorIso_hom_naturality_assoc,
    complexHomologyFunctorIso_coefficient_naturality]

/-- **Preservation of homology vanishing.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
H_iK=0\Longrightarrow H_i(F_cK)=0.
\]

Here zero denotes a zero object.

Source: derived here.
-/
theorem isZero_complex_homology_map_of_preservesHomology
    (K : HomologicalComplex C c) (h : IsZero (K.homology i)) :
    IsZero (((F.mapHomologicalComplex c).obj K).homology i) :=
  (F.map_isZero h).of_iso ((complexHomologyFunctorIso F c i).app K)

/-- **Faithful homology vanishing reflection.**

For abelian \(C,D\), let \(F:C\to D\) be additive and preserve homology. For a shape \(c\) and
degree \(i\), let \(F_c\) be the termwise functor and \(\epsilon_F(K):H_i(F_cK)\simeq F(H_iK)\).

\[
H_i(F_cK)=0\Longleftrightarrow H_iK=0.
\]

Assume additionally that \(F\) is faithful; zero denotes a zero object.

Source: derived here.
-/
theorem isZero_complex_homology_map_iff_of_faithful
    [F.Faithful] (K : HomologicalComplex C c) :
    IsZero (((F.mapHomologicalComplex c).obj K).homology i) ↔
      IsZero (K.homology i) := by
  refine ⟨fun h => ?_, isZero_complex_homology_map_of_preservesHomology F c i K⟩
  have hF : IsZero (F.obj (K.homology i)) :=
    h.of_iso ((complexHomologyFunctorIso F c i).app K).symm
  apply IsZero.iff_id_eq_zero.mpr
  apply F.map_injective
  simpa only [F.map_id, F.map_zero] using IsZero.iff_id_eq_zero.mp hF

end CategoryTheory.Functor
