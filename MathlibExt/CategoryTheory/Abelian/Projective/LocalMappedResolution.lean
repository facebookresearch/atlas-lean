/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.Algebra.Homology.Embedding.MapExtend
public import Mathlib.CategoryTheory.Abelian.Projective.Ext

/-!
**Mapped supplied projective resolution under local augmentation exactness.**

Let $F:C\to D$ be additive between abelian categories and let $P$ be a
specified projective resolution of $X$. The mapped chain complex has augmentation
$F(P)\to F(X)[0]$ obtained from $F(P.\pi)$ and the comparison of mapped single complexes.

If every object $F(P_i)$ is projective and this particular augmentation is a
quasi-isomorphism, these data form a specified projective resolution of $F(X)$.
No global exactness of $F$, global projective-preservation hypothesis or enough-projectives
assumption is needed. Its integer cochain complex is compared with $F(P^{\mathrm{cochain}})$
by the extension-by-zero comparison.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.ProjectiveResolution

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (F : C ⥤ D) [F.Additive] {X : C} (P : ProjectiveResolution X)

/-- **The mapped augmentation of a specified projective resolution.**

For $P\to X[0]$, map its augmentation by $F$ and then use the single-complex
comparison $F(X[0])\simeq F(X)[0]$. This specifies the precise augmentation
whose local quasi-isomorphism property is used in the mapped model.

Source: derived here.
-/
def localMappedAugmentation :
    (F.mapHomologicalComplex (.down ℕ)).obj P.complex ⟶ (ChainComplex.single₀ D).obj (F.obj X) :=
  (F.mapHomologicalComplex (.down ℕ)).map P.π ≫
    (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X

/-- **Degree-zero component of the mapped augmentation.**

For a specified projective resolution $P$ of $X$, the mapped augmentation
has degree-zero component $F(P.\pi_0)$ followed by the degree-zero single-complex comparison.

Source: derived here.
-/
theorem localMappedAugmentation_f_zero :
    (localMappedAugmentation F P).f 0 = F.map (P.π.f 0) ≫
      ((HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app X).f 0 := rfl

/-- **Specified mapped projective resolution from local structural data.**

For an additive $F$ and a specified resolution $P$ of $X$, assume every $F(P_i)$
projective and the displayed mapped augmentation a quasi-isomorphism.
The mapped complex with that augmentation is then a projective resolution of $F(X)$.
The hypotheses concern only this supplied model.

Source: derived here.
-/
def localMappedResolution
    (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
    (hπ : QuasiIso (localMappedAugmentation F P)) : ProjectiveResolution (F.obj X) where
  complex := (F.mapHomologicalComplex (.down ℕ)).obj P.complex
  projective := hP
  π := localMappedAugmentation F P
  quasiIso := hπ

/-- **Underlying chain complex of the local mapped model.**

For the given local projectivity and augmentation quasi-isomorphism hypotheses,
the model has exactly the mapped original chain complex $F(P)$.

Source: derived here.
-/
theorem localMappedResolution_complex
    (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
    (hπ : QuasiIso (localMappedAugmentation F P)) :
    (localMappedResolution F P hP hπ).complex =
      (F.mapHomologicalComplex (.down ℕ)).obj P.complex := rfl

/-- **Original mapped augmentation of the local model.**

For the given local structural hypotheses, the model augmentation is precisely
$F(P.\pi)$ followed by the mapped-single comparison to $F(X)[0]$.

Source: derived here.
-/
theorem localMappedResolution_π
    (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
    (hπ : QuasiIso (localMappedAugmentation F P)) :
    (localMappedResolution F P hP hπ).π = localMappedAugmentation F P := rfl

/-- **Canonical integer cochain comparison of the local mapped model.**

For the local mapped resolution, extending the mapped natural chain complex
by zero is canonically isomorphic to mapping the original integer cochain complex.
The comparison is constructed from the original component maps and $F(0)\simeq0$.

Source: derived here.
-/
def localMappedResolutionCochainIso
    (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
    (hπ : QuasiIso (localMappedAugmentation F P)) :
    (F.mapHomologicalComplex (.up ℤ)).obj P.cochainComplex ≅
      (localMappedResolution F P hP hπ).cochainComplex :=
  (F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).symm.app P.complex

/-- **Cochain component reader of the local mapped resolution.**

For $-m=n$, the degree-$n$ model comparison followed by the original natural-degree
component isomorphism is $F$ of the corresponding original component isomorphism for $P$.
This identifies coefficient maps without changing their lift universes or signs.

Source: derived here.
-/
theorem localMappedResolutionCochainIso_hom_f_XIso
    (hP : ∀ i : ℕ, Projective (F.obj (P.complex.X i)))
    (hπ : QuasiIso (localMappedAugmentation F P)) (n : ℤ) (m : ℕ) (h : -m = n) :
    (localMappedResolutionCochainIso F P hP hπ).hom.f n ≫
        ((localMappedResolution F P hP hπ).cochainComplexXIso n m h).hom =
      F.map (P.cochainComplexXIso n m h).hom := by
  let I := (F.mapHomologicalComplexExtendIso ComplexShape.embeddingDownNat).app P.complex
  change I.inv.f n ≫
      (((F.mapHomologicalComplex (.down ℕ)).obj P.complex).extendXIso
        ComplexShape.embeddingDownNat h).hom =
    F.map (P.complex.extendXIso ComplexShape.embeddingDownNat h).hom
  calc
    _ = I.inv.f n ≫ (I.hom.f n ≫
        F.map (P.complex.extendXIso ComplexShape.embeddingDownNat h).hom) :=
      congrArg (fun f => I.inv.f n ≫ f)
        (Functor.mapHomologicalComplexExtendIso_hom_app_f
          F ComplexShape.embeddingDownNat P.complex m n h).symm
    _ = _ := by
      have hI : I.inv.f n ≫ I.hom.f n = 𝟙 _ := by
        simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
          congrArg (fun f => f.f n) I.inv_hom_id
      rw [← Category.assoc, hI, Category.id_comp]

end CategoryTheory.ProjectiveResolution
