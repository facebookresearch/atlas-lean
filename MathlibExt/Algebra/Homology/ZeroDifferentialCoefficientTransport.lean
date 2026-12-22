/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ZeroDifferentialBoundaryFunctor

/-!
# Zero-morphism-preserving coefficients on actual zero-differential complexes

Any zero-morphism-preserving coefficient functor maps the given zero differentials to zero.
The native full-subcategory lift retains these original mapped complexes
and their morphisms. Cycles and homology comparisons use the existing
zero-differential degree charts; boundary comparison uses actual zero
objects. No global homology preservation or exactness hypothesis is needed.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD uE vE w

namespace HomologicalComplex.ZeroDifferential

variable {C : Type u} [Category.{v} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {I : Type w} {c : ComplexShape I}
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- **Actual mapped zero-differential complexes.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms between abelian categories, fix a complex shape $c$ on $I$, and write $\mathcal Z_c$
for the full category of zero-differential complexes. The native full-subcategory lift sends $K$
to the original mapped complex $FK$ and sends a complex map to its coefficient image.

Source: derived here. -/
def coefficientFunctor : Complexes C c ⥤ Complexes D c :=
  (objects D c).lift ((objects C c).ι ⋙ F.mapHomologicalComplex c)
    (fun K => by
      intro i j
      change F.map (K.obj.d i j) = 0
      rw [K.property i j, F.map_zero])

@[simp]
theorem coefficientFunctor_obj (K : Complexes C c) :
    ((coefficientFunctor F).obj K).obj = (F.mapHomologicalComplex c).obj K.obj := rfl

@[simp]
theorem coefficientFunctor_map {K L : Complexes C c} (f : K ⟶ L) :
    ((coefficientFunctor F).map f).hom = (F.mapHomologicalComplex c).map f.hom := rfl

/-- **Coefficient comparison of degree objects.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms between abelian categories, fix a complex shape $c$ on $I$, and write $\mathcal Z_c$
for the full category of zero-differential complexes. The degree objects give a natural
comparison $(FK)_i\cong F(K_i)$ with identity components.

Source: derived here. -/
def coefficientDegreeIso (i : I) :
    coefficientFunctor F ⋙ degreeFunctor D c i ≅ degreeFunctor C c i ⋙ F :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (by
      intro K L f
      change F.map (f.hom.f i) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (f.hom.f i)
      simp)

/-- **Coefficient comparison of zero-differential cycles.** Let $F:\mathcal C\to\mathcal D$ preserve
zero morphisms between abelian categories, fix a complex shape $c$ on $I$, and write $\mathcal
Z_c$ for the full category of zero-differential complexes. The existing cycle-to-degree
isomorphisms give a natural comparison $Z_i(FK)\cong F(Z_iK)$.

Source: derived here. -/
def coefficientCyclesIso (i : I) :
    coefficientFunctor F ⋙ cyclesFunctor D c i ≅ cyclesFunctor C c i ⋙ F :=
  Functor.isoWhiskerLeft (coefficientFunctor F) (cyclesIso D c i) ≪≫
    coefficientDegreeIso F i ≪≫ (Functor.isoWhiskerRight (cyclesIso C c i) F).symm

/-- **Coefficient comparison of zero-differential homology.** Let $F:\mathcal C\to\mathcal D$
preserve zero morphisms between abelian categories, fix a complex shape $c$ on $I$, and write
$\mathcal Z_c$ for the full category of zero-differential complexes. The existing
homology-to-degree isomorphisms give a natural comparison $H_i(FK)\cong F(H_iK)$.

Source: derived here. -/
def coefficientHomologyIso (i : I) :
    coefficientFunctor F ⋙ homologyDegreeFunctor D c i ≅ homologyDegreeFunctor C c i ⋙ F :=
  Functor.isoWhiskerLeft (coefficientFunctor F) (homologyDegreeIso D c i) ≪≫
    coefficientDegreeIso F i ≪≫ (Functor.isoWhiskerRight (homologyDegreeIso C c i) F).symm

/-- **Coefficient transport of the original class.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms between abelian categories, fix a complex shape $c$ on $I$, and write $\mathcal Z_c$
for the full category of zero-differential complexes. The comparison $e_i:H_i(FK)\to F(H_iK)$
satisfies $e_i\circ\operatorname{cl}_{FK,i}=F(\operatorname{cl}_{K,i})$.

Source: derived here. -/
@[reassoc]
theorem coefficientHomologyIso_class (i : I) (K : Complexes C c) :
    HomologicalComplex.zeroDifferentialClassMap ((coefficientFunctor F).obj K).obj i
        ((coefficientFunctor F).obj K).property ≫
          (coefficientHomologyIso F i).hom.app K =
      F.map (HomologicalComplex.zeroDifferentialClassMap K.obj i K.property) := by
  change HomologicalComplex.zeroDifferentialClassMap ((coefficientFunctor F).obj K).obj i
      ((coefficientFunctor F).obj K).property ≫
        ((homologyDegreeIso D c i).hom.app ((coefficientFunctor F).obj K) ≫
          (𝟙 (F.obj (K.obj.X i)) ≫ F.map ((homologyDegreeIso C c i).inv.app K))) = _
  rw [← Category.assoc, homologyIso_class, Category.id_comp, Category.id_comp,
    homologyDegreeIso_inv_app]

/-- **Coefficient comparison of zero boundaries.** Let $F:\mathcal C\to\mathcal D$ preserve zero
morphisms between abelian categories, fix a complex shape $c$ on $I$, and write $\mathcal Z_c$
for the full category of zero-differential complexes. Both $B_i(FK)$ and $F(B_iK)$ are zero, and
their unique isomorphisms give a natural comparison $B_i(FK)\cong F(B_iK)$.

Source: derived here. -/
def coefficientBoundaryIso (i : I) :
    coefficientFunctor F ⋙ boundaryFunctor D c i ≅ boundaryFunctor C c i ⋙ F :=
  NatIso.ofComponents
    (fun K => IsZero.iso
      (boundaryObject_isZero D c i ((coefficientFunctor F).obj K))
      (F.map_isZero (boundaryObject_isZero C c i K)))
    (by
      intro K L f
      exact (boundaryObject_isZero D c i ((coefficientFunctor F).obj K)).eq_of_src _ _)

variable {F} {G : C ⥤ D} [G.PreservesZeroMorphisms]

/-- **Actual coefficient transformation on zero complexes.** Let $F:\mathcal C\to\mathcal D$
preserve zero morphisms between abelian categories, fix a complex shape $c$ on $I$, and write
$\mathcal Z_c$ for the full category of zero-differential complexes. For another
zero-morphism-preserving functor $G$ and a natural transformation $\tau:F\to G$, the original
component maps form a transformation between the two coefficient lifts.

Source: derived here. -/
def coefficientTransformation (τ : F ⟶ G) : coefficientFunctor F ⟶ coefficientFunctor G where
  app K := ObjectProperty.homMk ((τ.mapHomologicalComplex c).app K.obj)
  naturality K L f := by
    apply ObjectProperty.hom_ext
    exact (τ.mapHomologicalComplex c).naturality f.hom

@[simp]
theorem coefficientTransformation_app_hom (τ : F ⟶ G) (K : Complexes C c) :
    ((coefficientTransformation τ).app K).hom = (τ.mapHomologicalComplex c).app K.obj := rfl

/-- **Identity coefficient comparison.** Let $\mathcal C$ be an abelian category, let $c$ be a
complex shape on $I$, and let $\mathcal Z_c(\mathcal C)$ be the full category of complexes of
shape $c$ whose differentials are zero. For the identity functor of $\mathcal C$, the native
mapped-complex comparison gives a natural isomorphism from the coefficient lift to the identity
of $\mathcal Z_c(\mathcal C)$.

Source: derived here. -/
def coefficientIdentityIso : coefficientFunctor (𝟭 C) ≅ 𝟭 (Complexes C c) :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk ((Functor.mapHomologicalComplexIdIso C c).app K.obj))
    (by
      intro K L f
      apply ObjectProperty.hom_ext
      exact (Functor.mapHomologicalComplexIdIso C c).hom.naturality f.hom)

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  (H : D ⥤ E) [H.PreservesZeroMorphisms]
variable (F)

/-- **Composition of coefficient lifts.** Let $F:\mathcal C\to\mathcal D$ preserve zero morphisms
between abelian categories, fix a complex shape $c$ on $I$, and write $\mathcal Z_c$ for the
full category of zero-differential complexes. For $G:\mathcal D\to\mathcal E$ preserving zero
morphisms between abelian categories, the native complex-functor comparison gives a natural
isomorphism from the successive lifts of $F$ and $G$ to the lift of $G\circ F$.

Source: derived here. -/
def coefficientCompositionIso :
    coefficientFunctor F ⋙ coefficientFunctor H ≅ coefficientFunctor (F ⋙ H) :=
  NatIso.ofComponents
    (fun K => ObjectProperty.isoMk
      ((Functor.mapHomologicalComplexCompIso (F := F) (G := H) (H := F ⋙ H)
        (Iso.refl (F ⋙ H)) c).app K.obj))
    (by
      intro K L f
      apply ObjectProperty.hom_ext
      exact (Functor.mapHomologicalComplexCompIso (F := F) (G := H) (H := F ⋙ H)
        (Iso.refl (F ⋙ H)) c).hom.naturality f.hom)

end HomologicalComplex.ZeroDifferential
