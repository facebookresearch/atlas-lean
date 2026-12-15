/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive coefficients and homotopy categories

Let $\mathcal C$ and $\mathcal D$ be preadditive categories and fix a complex shape $\omega$. An
additive functor $F$ induces a functor $F_*$ on complexes and a functor $\overline F$ on their
homotopy classes. These assignments are functorial in natural transformations. If $q_{\mathcal
C}$ and $q_{\mathcal D}$ are the quotient functors, the comparison $\overline F q_{\mathcal
C}\cong q_{\mathcal D}F_*$ is natural in $F$.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u v u' v' w

namespace CategoryTheory.AdditiveFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {D : Type u'} [Category.{v'} D] [Preadditive D]
variable {ι : Type w} (c : ComplexShape ι)

/-- Let $\mathcal C,\mathcal D$ be preadditive categories and fix a complex shape $\omega$. Write
$F_*$ for componentwise application of an additive functor $F:\mathcal C\to\mathcal D$. The
assignment $F\mapsto F_*$ is functorial on additive coefficient functors and their natural
transformations.

Source: derived here.
-/
def homologicalComplexFunctor : (C ⥤+ D) ⥤
    (HomologicalComplex C c ⥤ HomologicalComplex D c) where
  obj F := F.obj.mapHomologicalComplex c
  map τ := ((AdditiveFunctor.forget C D).map τ).mapHomologicalComplex c
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id]
    exact NatTrans.mapHomologicalComplex_id c F.obj
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp]
    exact NatTrans.mapHomologicalComplex_comp c _ _

/-- For preadditive categories $\mathcal C,\mathcal D$ and a fixed complex shape, write $\overline
F$ for the homotopy-category functor induced by an additive $F:\mathcal C\to\mathcal D$. The
assignment $F\mapsto\overline F$ is functorial on additive coefficient functors and their
natural transformations.

Source: derived here.
-/
def homotopyCategoryFunctor : (C ⥤+ D) ⥤
    (HomotopyCategory C c ⥤ HomotopyCategory D c) where
  obj F := F.obj.mapHomotopyCategory c
  map τ := ((AdditiveFunctor.forget C D).map τ).mapHomotopyCategory c
  map_id F := by
    rw [(AdditiveFunctor.forget C D).map_id]
    exact NatTrans.mapHomotopyCategory_id c F.obj
  map_comp τ σ := by
    rw [(AdditiveFunctor.forget C D).map_comp]
    exact NatTrans.mapHomotopyCategory_comp c _ _

@[simp] theorem homologicalComplexFunctor_obj (F : C ⥤+ D) :
    (homologicalComplexFunctor c).obj F = F.obj.mapHomologicalComplex c := rfl

@[simp] theorem homotopyCategoryFunctor_obj (F : C ⥤+ D) :
    (homotopyCategoryFunctor c).obj F = F.obj.mapHomotopyCategory c := rfl

/-- Let $F,G:\mathcal C\to\mathcal D$ be additive functors between preadditive categories and
$\tau:F\Rightarrow G$. On every complex $K$, the induced coefficient map $\tau_K:F(K)\to G(K)$
has degree-$n$ component $\tau_{K_n}$.

Source: derived here.
-/
theorem homologicalComplexFunctor_map_app {F G : C ⥤+ D} (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    ((homologicalComplexFunctor c).map τ).app K =
      (((AdditiveFunctor.forget C D).map τ).mapHomologicalComplex c).app K := rfl

/-- Let $\tau:F\Rightarrow G$ be a transformation of additive functors between preadditive
categories. If $q$ denotes passage to homotopy classes, the induced transformation on the class
of a complex $K$ is $q(\tau_K)$, where $(\tau_K)_n=\tau_{K_n}$.

Source: derived here.
-/
theorem homotopyCategoryFunctor_map_original {F G : C ⥤+ D} (τ : F ⟶ G)
    (K : HomologicalComplex C c) :
    ((homotopyCategoryFunctor c).map τ).app ((HomotopyCategory.quotient C c).obj K) =
      (HomotopyCategory.quotient D c).map
        ((((AdditiveFunctor.forget C D).map τ).mapHomologicalComplex c).app K) := rfl

/-- For an additive functor $F:\mathcal C\to\mathcal D$ between preadditive categories, let $F_*$ be
componentwise complex transport, $\overline F$ its homotopy-category functor, and $q_{\mathcal
C},q_{\mathcal D}$ the quotient functors. The comparisons $\overline Fq_{\mathcal C}\cong
q_{\mathcal D}F_*$ are natural as $F$ varies.

Source: derived here.
-/
def quotientFactors :
    homotopyCategoryFunctor c ⋙
        ((Functor.whiskeringLeft (HomologicalComplex C c) (HomotopyCategory C c)
          (HomotopyCategory D c)).obj (HomotopyCategory.quotient C c)) ≅
      homologicalComplexFunctor c ⋙
        ((Functor.whiskeringRight (HomologicalComplex C c) (HomologicalComplex D c)
          (HomotopyCategory D c)).obj (HomotopyCategory.quotient D c)) :=
  NatIso.ofComponents (fun F => F.obj.mapHomotopyCategoryFactors c) (by
    intro F G τ
    ext K
    let σ := (AdditiveFunctor.forget C D).map τ
    change (σ.mapHomotopyCategory c).app ((HomotopyCategory.quotient C c).obj K) ≫
        (G.obj.mapHomotopyCategoryFactors c).hom.app K =
      (F.obj.mapHomotopyCategoryFactors c).hom.app K ≫
        (HomotopyCategory.quotient D c).map ((σ.mapHomologicalComplex c).app K)
    have h : (σ.mapHomotopyCategory c).app ((HomotopyCategory.quotient C c).obj K) =
        (HomotopyCategory.quotient D c).map ((σ.mapHomologicalComplex c).app K) := rfl
    rw [Functor.mapHomotopyCategoryFactors_hom_app,
      Functor.mapHomotopyCategoryFactors_hom_app, Category.comp_id, Category.id_comp, h])

end CategoryTheory.AdditiveFunctor
