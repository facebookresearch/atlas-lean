/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CochainComplex.SmartTruncationHomotopyFunctor

/-!
# Degreewise natural homotopies of complex-valued diagrams

A natural diagram homotopy is a family of native homotopies which strictly
intertwines every diagram arrow in every pair of degrees. Its indexing category,
complex shape, object category and morphism universes are independent.

The strict square is input data for an arbitrary filtered diagram. It is earned
automatically for the canonical smart upper-truncation filtration by the new
ambient truncation construction. An arbitrary ambient homotopy is never assumed
to preserve an unrelated supplied filtration.

Reindexing, homotopy composition and additive coefficient images preserve the
strict squares. Smart truncation can then be applied to each stage of an
unbounded cochain diagram without an ambient boundedness premise.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u v uD vD uI vI uJ vJ w

namespace HomologicalComplex

variable {I : Type uI} [Category.{vI} I]
  {C : Type u} [Category.{v} C] [Preadditive C]
  {A : Type w} {c : ComplexShape A}
  {F G H : I ⥤ HomologicalComplex C c}

/-- Native homotopies of diagram components with strict degreewise naturality.
No hypothesis about zero stages, isomorphisms or convergence is part of the data. -/
structure NaturalDiagramHomotopy (α β : F ⟶ G) where
  app : ∀ i, _root_.Homotopy (α.app i) (β.app i)
  naturality : ∀ {i j : I} (f : i ⟶ j) (n m : A),
    (F.map f).f n ≫ (app j).hom n m = (app i).hom n m ≫ (G.map f).f m

namespace NaturalDiagramHomotopy

variable {α β γ : F ⟶ G}

/-- The reflexive natural homotopy uses the native zero-component homotopy. -/
def refl (α : F ⟶ G) : NaturalDiagramHomotopy α α where
  app i := Homotopy.refl (α.app i)
  naturality f n m := by simp

/-- Reversing a natural homotopy reverses every native component witness. -/
def symm (h : NaturalDiagramHomotopy α β) : NaturalDiagramHomotopy β α where
  app i := (h.app i).symm
  naturality f n m := by
    simpa only [Homotopy.symm_hom, Preadditive.comp_neg, Preadditive.neg_comp] using
      congrArg Neg.neg (h.naturality f n m)

/-- Consecutive natural homotopies compose using native homotopy transitivity. -/
def trans (h : NaturalDiagramHomotopy α β) (k : NaturalDiagramHomotopy β γ) :
    NaturalDiagramHomotopy α γ where
  app i := (h.app i).trans (k.app i)
  naturality f n m := by
    simp only [Homotopy.trans_hom, Preadditive.comp_add, Preadditive.add_comp]
    rw [h.naturality f n m, k.naturality f n m]

/-- Horizontal composition of two natural homotopies uses the native
composition witnesses and the actual naturality of both endpoint maps. -/
def comp {α β : F ⟶ G} {γ δ : G ⟶ H}
    (h : NaturalDiagramHomotopy α β) (k : NaturalDiagramHomotopy γ δ) :
    NaturalDiagramHomotopy (α ≫ γ) (β ≫ δ) where
  app i := (h.app i).comp (k.app i)
  naturality := by
    intro i j f n m
    have hβ := congr_hom (β.naturality f) n
    have hγ := congr_hom (γ.naturality f) m
    simp only [HomologicalComplex.comp_f] at hβ hγ
    have hh := congrArg (fun z => z ≫ (γ.app j).f m) (h.naturality f n m)
    have hβk := congrArg (fun z => z ≫ (k.app j).hom n m) hβ
    simp only [Category.assoc] at hh hβk
    simp only [Homotopy.comp, Homotopy.trans_hom, Homotopy.compRight_hom,
      Homotopy.compLeft_hom, Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
    rw [hh, hγ, hβk, k.naturality f n m]

/-- The horizontal witness retains the native sum of the two component paths. -/
theorem comp_hom {α β : F ⟶ G} {γ δ : G ⟶ H}
    (h : NaturalDiagramHomotopy α β) (k : NaturalDiagramHomotopy γ δ)
    (i : I) (n m : A) :
    ((h.comp k).app i).hom n m =
      (h.app i).hom n m ≫ (γ.app i).f m + (β.app i).f n ≫ (k.app i).hom n m := rfl

/-- Reindexing an arbitrary complex-valued diagram preserves its actual
homotopy squares, with a separate indexing-category universe. -/
def whiskerLeft {J : Type uJ} [Category.{vJ} J] (P : J ⥤ I)
    (h : NaturalDiagramHomotopy α β) :
    NaturalDiagramHomotopy (Functor.whiskerLeft P α)
      (Functor.whiskerLeft P β) where
  app j := h.app (P.obj j)
  naturality f n m := h.naturality (P.map f) n m

/-- Reindexing keeps each actual component witness, rather than replacing
the diagram by a pointwise equality in its homotopy category. -/
theorem whiskerLeft_app {J : Type uJ} [Category.{vJ} J] (P : J ⥤ I)
    (h : NaturalDiagramHomotopy α β) (j : J) :
    (h.whiskerLeft P).app j = h.app (P.obj j) := rfl

/-- Native homotopy-category maps agree stage by stage for a natural homotopy. -/
theorem quotient_eq (h : NaturalDiagramHomotopy α β) :
    Functor.whiskerRight α (HomotopyCategory.quotient C c) =
      Functor.whiskerRight β (HomotopyCategory.quotient C c) := by
  apply NatTrans.ext
  funext i
  exact HomotopyCategory.eq_of_homotopy _ _ (h.app i)

variable [CategoryWithHomology C]

/-- Fixed-degree homology maps agree stage by stage for a natural homotopy. -/
theorem homology_eq (h : NaturalDiagramHomotopy α β) (n : A) :
    Functor.whiskerRight α (HomologicalComplex.homologyFunctor C c n) =
      Functor.whiskerRight β (HomologicalComplex.homologyFunctor C c n) := by
  apply NatTrans.ext
  funext i
  exact (h.app i).homologyMap_eq n

variable {D : Type uD} [Category.{vD} D] [Preadditive D]

/-- An additive coefficient image preserves an arbitrary diagram homotopy's
strict squares. No preservation of kernels, cokernels or products is needed. -/
def map (P : C ⥤ D) [P.Additive] (h : NaturalDiagramHomotopy α β) :
    NaturalDiagramHomotopy
      (Functor.whiskerRight α (P.mapHomologicalComplex c))
      (Functor.whiskerRight β (P.mapHomologicalComplex c)) where
  app i := P.mapHomotopy (h.app i)
  naturality f n m := by
    simpa only [Functor.comp_obj, Functor.comp_map,
      Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_map_f,
      Functor.mapHomotopy_hom, Functor.map_comp] using
      P.congr_map (h.naturality f n m)

/-- The coefficient image retains the image of each actual component. -/
theorem map_hom (P : C ⥤ D) [P.Additive] (h : NaturalDiagramHomotopy α β)
    (i : I) (n m : A) :
    ((h.map P).app i).hom n m = P.map ((h.app i).hom n m) := rfl

end NaturalDiagramHomotopy

end HomologicalComplex

namespace CochainComplex

variable {I : Type uI} [Category.{vI} I]
  {C : Type u} [Category.{v} C] [Preadditive C]
  [CategoryTheory.Limits.HasZeroObject C] [CategoryWithHomology C]
  {F G : I ⥤ CochainComplex C ℤ} {α β : F ⟶ G}

/-- Applying a fixed upper smart truncation to every stage preserves all
strict diagram homotopy squares of an unbounded complex-valued diagram. -/
def _root_.HomologicalComplex.NaturalDiagramHomotopy.smartTruncLE
    (h : HomologicalComplex.NaturalDiagramHomotopy α β) (cut : ℤ) :
    HomologicalComplex.NaturalDiagramHomotopy
      (Functor.whiskerRight α ((ComplexShape.embeddingUpIntLE cut).truncLEFunctor C))
      (Functor.whiskerRight β ((ComplexShape.embeddingUpIntLE cut).truncLEFunctor C)) where
  app i := (h.app i).smartTruncLE cut
  naturality f n m :=
    smartTruncLE_hom_naturality (h.app _) (h.app _) (F.map f) (G.map f)
      (h.naturality f) cut n m

/-- Applying a fixed lower smart truncation preserves all strict squares
of an unbounded complex-valued diagram. -/
def _root_.HomologicalComplex.NaturalDiagramHomotopy.smartTruncGE
    (h : HomologicalComplex.NaturalDiagramHomotopy α β) (cut : ℤ) :
    HomologicalComplex.NaturalDiagramHomotopy
      (Functor.whiskerRight α ((ComplexShape.embeddingUpIntGE cut).truncGEFunctor C))
      (Functor.whiskerRight β ((ComplexShape.embeddingUpIntGE cut).truncGEFunctor C)) where
  app i := (h.app i).smartTruncGE cut
  naturality f n m :=
    smartTruncGE_hom_naturality (h.app _) (h.app _) (F.map f) (G.map f)
      (h.naturality f) cut n m

variable {K L : CochainComplex C ℤ} {f g : K ⟶ L}

/-- The canonical smart-truncation filtration earns a natural diagram
homotopy from an arbitrary ambient homotopy of cochain maps. -/
def smartTruncLEFiltrationNaturalHomotopy (h : _root_.Homotopy f g) :
    HomologicalComplex.NaturalDiagramHomotopy
      (smartTruncLEFiltrationMap f) (smartTruncLEFiltrationMap g) where
  app cut := h.smartTruncLE cut
  naturality a n m := smartTruncLETransition_homotopy_naturality h (leOfHom a) n m

/-- The canonical filtration's natural homotopy retains its actual cut witness. -/
theorem smartTruncLEFiltrationNaturalHomotopy_app
    (h : _root_.Homotopy f g) (cut : ℤ) :
    (smartTruncLEFiltrationNaturalHomotopy h).app cut = h.smartTruncLE cut := rfl

/-- Any reindexed integer-cut filtration retains the earned strict squares. -/
def smartTruncLEFiltrationNaturalHomotopy_reindex
    {J : Type uJ} [Category.{vJ} J] (P : J ⥤ ℤ) (h : _root_.Homotopy f g) :
    HomologicalComplex.NaturalDiagramHomotopy
      (Functor.whiskerLeft P (smartTruncLEFiltrationMap f))
      (Functor.whiskerLeft P (smartTruncLEFiltrationMap g)) :=
  (smartTruncLEFiltrationNaturalHomotopy h).whiskerLeft P

end CochainComplex
