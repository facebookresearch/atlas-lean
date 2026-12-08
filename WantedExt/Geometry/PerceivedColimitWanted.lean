/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import Mathlib.CategoryTheory.Limits.HasLimits

@[expose] public section

universe u v w

namespace MathlibExt.Geometry.PerceivedColimitWanted

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-- The contravariant diagram of exponentials with codomain `M`. -/
def exponentialDiagram {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [MonoidalClosed E] {J : Type w} [SmallCategory J] (M : E) (F : J ⥤ E) :
    Jᵒᵖ ⥤ E :=
  F.op ⋙ MonoidalClosed.internalHom ⋙ (evaluation E E).obj M

/-- The cone whose legs restrict maps into `M` along the given cocone. -/
def restrictionCone {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [MonoidalClosed E] {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E}
    (c : Cocone F) : Cone (exponentialDiagram M F) where
  pt := (ihom c.pt).obj M
  π :=
    { app := fun j => (MonoidalClosed.pre (c.ι.app j.unop)).app M
      naturality := by
        intro i j f
        change 𝟙 _ ≫ (MonoidalClosed.pre (c.ι.app j.unop)).app M =
          (MonoidalClosed.pre (c.ι.app i.unop)).app M ≫
            (MonoidalClosed.pre (F.map f.unop)).app M
        rw [Category.id_comp, ← NatTrans.comp_app, ← MonoidalClosed.pre_map, c.w f.unop] }

/-- `M` perceives a cocone as a colimit when its restriction cone is limiting. -/
def PerceivesColimit {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [MonoidalClosed E] {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E}
    (c : Cocone F) : Prop :=
  Nonempty (IsLimit (restrictionCone M c))

/--
An object of a cartesian closed category perceives a cocone as a colimit when restriction
of exponentials forms a limit cone. This is equivalent to unique extension of compatible
families at every stage and, when a limit is chosen, to the canonical comparison map being
an isomorphism. Every actual colimit is perceived; the definition itself assumes no colimit
property of the original cocone. Here the cartesian tensor `S ⊗ X` denotes the product `S × X`.

Source: A. Kock, *Synthetic Differential Geometry*, second edition, London Mathematical
Society Lecture Note Series 333, Cambridge University Press, 2006, Appendix D, opening
definition and example (D.1).
-/
public theorem_wanted perceivesColimit_characterizations
    {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E] [MonoidalClosed E]
    {J : Type w} [SmallCategory J] (M : E) (F : J ⥤ E) (c : Cocone F) :
    (PerceivesColimit M c ↔
      ∀ (S : E) (p : ∀ j : J, S ⊗ F.obj j ⟶ M),
        (∀ (i j : J) (f : i ⟶ j), S ◁ F.map f ≫ p j = p i) →
          ∃! g : S ⊗ c.pt ⟶ M, ∀ j : J, S ◁ c.ι.app j ≫ g = p j) ∧
    (∀ [HasLimit (exponentialDiagram M F)],
      PerceivesColimit M c ↔
        IsIso (limit.lift (exponentialDiagram M F) (restrictionCone M c))) ∧
    (Nonempty (IsColimit c) → PerceivesColimit M c)

end MathlibExt.Geometry.PerceivedColimitWanted
