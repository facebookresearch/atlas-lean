/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# An object perceiving a cocone as a colimit

In a cartesian closed category, an object `M` perceives a cocone `c` on a diagram `F`
as a colimit when the cone restricting exponentials into `M` along `c` is a limit cone.
This module defines the diagram of exponentials, the restriction cone and the perceiving
predicate, and proves two characterizations (unique extension of compatible families at
every stage, and, when the limit exists, the comparison map to the chosen limit being an
isomorphism) and that every colimit cocone is perceived.

Source: A. Kock, *Synthetic Differential Geometry*, second edition, London Mathematical
Society Lecture Note Series 333, Cambridge University Press, 2006, Appendix D, opening
definition and example (D.1).
-/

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

/-- The morphisms of the exponential diagram precompose with the diagram maps. -/
private theorem exponentialDiagram_map {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] {J : Type w} [SmallCategory J]
    (M : E) (F : J ⥤ E) {i j : Jᵒᵖ} (f : i ⟶ j) :
    (exponentialDiagram M F).map f = (MonoidalClosed.pre (F.map f.unop)).app M := rfl

/-- Currying exchanges precomposition on exponentials for whiskering on stages. -/
private theorem curry_braiding_comp_pre_app {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {S X Y M : E} (g : Y ⟶ X) (q : S ⊗ X ⟶ M) :
    MonoidalClosed.curry ((β_ X S).hom ≫ q) ≫ (MonoidalClosed.pre g).app M =
      MonoidalClosed.curry ((β_ Y S).hom ≫ (S ◁ g ≫ q)) := by
  rw [MonoidalClosed.curry_pre_app, ← Category.assoc,
    BraidedCategory.braiding_naturality_left, Category.assoc]

/-- Maps out of a staged tensor are determined by their curried braided forms. -/
private theorem eq_of_curry_braiding_eq {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {S X M : E} {q₁ q₂ : S ⊗ X ⟶ M}
    (h : MonoidalClosed.curry ((β_ X S).hom ≫ q₁) =
      MonoidalClosed.curry ((β_ X S).hom ≫ q₂)) : q₁ = q₂ := by
  have h2 : (β_ X S).hom ≫ q₁ = (β_ X S).hom ≫ q₂ :=
    MonoidalClosed.curry_injective h
  have h3 := congrArg (fun r : X ⊗ S ⟶ M => (β_ X S).inv ≫ r) h2
  simpa using h3

/-- A compatible family determines a cone over the exponential diagram. -/
private def coneOfCompatibleFamily {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M S : E) {F : J ⥤ E}
    (p : ∀ j : J, S ⊗ F.obj j ⟶ M)
    (hcompat : ∀ (i j : J) (f : i ⟶ j), S ◁ F.map f ≫ p j = p i) :
    Cone (exponentialDiagram M F) where
  pt := S
  π :=
    { app := fun j => MonoidalClosed.curry ((β_ (F.obj j.unop) S).hom ≫ p j.unop)
      naturality := by
        intro i j f
        change 𝟙 _ ≫ MonoidalClosed.curry ((β_ (F.obj j.unop) S).hom ≫ p j.unop) =
          MonoidalClosed.curry ((β_ (F.obj i.unop) S).hom ≫ p i.unop) ≫
            (MonoidalClosed.pre (F.map f.unop)).app M
        rw [Category.id_comp, curry_braiding_comp_pre_app, hcompat j.unop i.unop f.unop] }

/-- The family of maps at the stage of a cone over the exponential diagram. -/
private def familyOfCone {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E]
    [MonoidalClosed E] [BraidedCategory E] {J : Type w} [SmallCategory J]
    (M : E) {F : J ⥤ E} (s : Cone (exponentialDiagram M F)) :
    ∀ j : J, s.pt ⊗ F.obj j ⟶ M :=
  fun j => (β_ (F.obj j) s.pt).inv ≫ MonoidalClosed.uncurry (s.π.app (Opposite.op j))

/-- Currying the family of a cone recovers the cone legs. -/
private theorem familyOfCone_curry {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E}
    (s : Cone (exponentialDiagram M F)) (j : J) :
    MonoidalClosed.curry ((β_ (F.obj j) s.pt).hom ≫ familyOfCone M s j) =
      s.π.app (Opposite.op j) := by
  have h : (β_ (F.obj j) s.pt).hom ≫ familyOfCone M s j =
      MonoidalClosed.uncurry (s.π.app (Opposite.op j)) :=
    Iso.hom_inv_id_assoc _ _
  have step1 : MonoidalClosed.curry ((β_ (F.obj j) s.pt).hom ≫ familyOfCone M s j)
      = MonoidalClosed.curry (MonoidalClosed.uncurry (s.π.app (Opposite.op j))) :=
    congrArg MonoidalClosed.curry h
  have step2 : MonoidalClosed.curry (MonoidalClosed.uncurry (s.π.app (Opposite.op j)))
      = s.π.app (Opposite.op j) :=
    MonoidalClosed.curry_uncurry _
  exact step1.trans step2

/-- The family of a cone is compatible. -/
private theorem familyOfCone_compat {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E}
    (s : Cone (exponentialDiagram M F)) :
    ∀ (i j : J) (f : i ⟶ j),
      s.pt ◁ F.map f ≫ familyOfCone M s j = familyOfCone M s i := by
  intro i j f
  refine eq_of_curry_braiding_eq ?_
  rw [← curry_braiding_comp_pre_app, familyOfCone_curry, familyOfCone_curry]
  have nat := s.w (Opposite.op f)
  rw [exponentialDiagram_map] at nat
  exact nat

/-- Unique extension of compatible families at every stage. -/
private abbrev UniqueStageExtension {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] {J : Type w} [SmallCategory J]
    (M : E) (F : J ⥤ E) (c : Cocone F) : Prop :=
  ∀ (S : E) (p : ∀ j : J, S ⊗ F.obj j ⟶ M),
    (∀ (i j : J) (f : i ⟶ j), S ◁ F.map f ≫ p j = p i) →
      ∃! g : S ⊗ c.pt ⟶ M, ∀ j : J, S ◁ c.ι.app j ≫ g = p j

/-- The chosen extension of the family of a cone. -/
private noncomputable def chosenExtension {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E} {c : Cocone F}
    (H : UniqueStageExtension M F c) (s : Cone (exponentialDiagram M F)) :
    s.pt ⊗ c.pt ⟶ M :=
  Classical.choose ((H s.pt _ (familyOfCone_compat M s)).exists)

/-- The chosen extension restricts to the family of the cone. -/
private theorem chosenExtension_spec {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E} {c : Cocone F}
    (H : UniqueStageExtension M F c) (s : Cone (exponentialDiagram M F)) :
    ∀ j : J, s.pt ◁ c.ι.app j ≫ chosenExtension M H s = familyOfCone M s j :=
  Classical.choose_spec ((H s.pt (familyOfCone M s) (familyOfCone_compat M s)).exists)

/-- The lift to the restriction cone sends a cone to its curried chosen extension. -/
private noncomputable def limitLiftOf {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E} {c : Cocone F}
    (H : UniqueStageExtension M F c) (s : Cone (exponentialDiagram M F)) :
    s.pt ⟶ (restrictionCone M c).pt :=
  MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫ chosenExtension M H s)

/-- The lift to the restriction cone commutes with the cone legs. -/
private theorem limitLiftOf_fac {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E} {c : Cocone F}
    (H : UniqueStageExtension M F c) (s : Cone (exponentialDiagram M F))
    (j : Jᵒᵖ) :
    limitLiftOf M H s ≫ (restrictionCone M c).π.app j = s.π.app j := by
  have s1 : limitLiftOf M H s ≫ (restrictionCone M c).π.app j
      = MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫ chosenExtension M H s) ≫
          (MonoidalClosed.pre (c.ι.app j.unop)).app M := rfl
  have s2 : MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫ chosenExtension M H s) ≫
          (MonoidalClosed.pre (c.ι.app j.unop)).app M
      = MonoidalClosed.curry ((β_ (F.obj j.unop) s.pt).hom ≫
          (s.pt ◁ c.ι.app j.unop ≫ chosenExtension M H s)) :=
    curry_braiding_comp_pre_app _ _
  have s3 : MonoidalClosed.curry ((β_ (F.obj j.unop) s.pt).hom ≫
          (s.pt ◁ c.ι.app j.unop ≫ chosenExtension M H s))
      = MonoidalClosed.curry ((β_ (F.obj j.unop) s.pt).hom ≫
          familyOfCone M s j.unop) :=
    congrArg MonoidalClosed.curry
      (congrArg ((β_ (F.obj j.unop) s.pt).hom ≫ ·)
        (chosenExtension_spec M H s j.unop))
  have s4 : MonoidalClosed.curry ((β_ (F.obj j.unop) s.pt).hom ≫
          familyOfCone M s j.unop)
      = s.π.app j :=
    familyOfCone_curry M (s := s) (j := j.unop)
  exact s1.trans (s2.trans (s3.trans s4))

/-- The lift to the restriction cone is the unique such map. -/
private theorem limitLiftOf_uniq {E : Type u} [Category.{v} E]
    [CartesianMonoidalCategory E] [MonoidalClosed E] [BraidedCategory E]
    {J : Type w} [SmallCategory J] (M : E) {F : J ⥤ E} {c : Cocone F}
    (H : UniqueStageExtension M F c) (s : Cone (exponentialDiagram M F))
    (m : s.pt ⟶ (restrictionCone M c).pt)
    (hm : ∀ j, m ≫ (restrictionCone M c).π.app j = s.π.app j) :
    m = limitLiftOf M H s := by
  have hmem : ∀ k : J, s.pt ◁ c.ι.app k ≫
      ((β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m) = familyOfCone M s k := by
    intro k
    refine eq_of_curry_braiding_eq ?_
    have u1 : MonoidalClosed.curry ((β_ (F.obj k) s.pt).hom ≫
            (s.pt ◁ c.ι.app k ≫
              ((β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m)))
        = MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫
            ((β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m)) ≫
            (MonoidalClosed.pre (c.ι.app k)).app M :=
      (curry_braiding_comp_pre_app _ _).symm
    have u2 : MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫
            ((β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m)) ≫
            (MonoidalClosed.pre (c.ι.app k)).app M
        = MonoidalClosed.curry (MonoidalClosed.uncurry m) ≫
            (MonoidalClosed.pre (c.ι.app k)).app M :=
      congrArg (· ≫ (MonoidalClosed.pre (c.ι.app k)).app M)
        (congrArg MonoidalClosed.curry (Iso.hom_inv_id_assoc _ _))
    have u3 : MonoidalClosed.curry (MonoidalClosed.uncurry m) ≫
            (MonoidalClosed.pre (c.ι.app k)).app M
        = m ≫ (MonoidalClosed.pre (c.ι.app k)).app M :=
      congrArg (· ≫ (MonoidalClosed.pre (c.ι.app k)).app M)
        (MonoidalClosed.curry_uncurry m)
    have u4 : m ≫ (MonoidalClosed.pre (c.ι.app k)).app M
        = MonoidalClosed.curry ((β_ (F.obj k) s.pt).hom ≫ familyOfCone M s k) := by
      have hk := hm (Opposite.op k)
      have hfc := familyOfCone_curry M (s := s) (j := k)
      exact hk.trans hfc.symm
    exact u1.trans (u2.trans (u3.trans u4))
  have huniq : (β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m =
      chosenExtension M H s :=
    (H s.pt (familyOfCone M s) (familyOfCone_compat M s)).unique hmem
      (chosenExtension_spec M H s)
  have v1 : m = MonoidalClosed.curry (MonoidalClosed.uncurry m) :=
    (MonoidalClosed.curry_uncurry m).symm
  have v2 : MonoidalClosed.curry (MonoidalClosed.uncurry m)
      = MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫
          ((β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m)) :=
    congrArg MonoidalClosed.curry (Iso.hom_inv_id_assoc _ _).symm
  have v3 : MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫
          ((β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m))
      = limitLiftOf M H s := by
    change MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫
      ((β_ c.pt s.pt).inv ≫ MonoidalClosed.uncurry m)) =
      MonoidalClosed.curry ((β_ c.pt s.pt).hom ≫ chosenExtension M H s)
    exact congrArg MonoidalClosed.curry
      (congrArg ((β_ c.pt s.pt).hom ≫ ·) huniq)
  exact v1.trans (v2.trans v3)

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
public theorem perceivesColimit_characterizations
    {E : Type u} [Category.{v} E] [CartesianMonoidalCategory E] [MonoidalClosed E]
    {J : Type w} [SmallCategory J] (M : E) (F : J ⥤ E) (c : Cocone F) :
    (PerceivesColimit M c ↔
      ∀ (S : E) (p : ∀ j : J, S ⊗ F.obj j ⟶ M),
        (∀ (i j : J) (f : i ⟶ j), S ◁ F.map f ≫ p j = p i) →
          ∃! g : S ⊗ c.pt ⟶ M, ∀ j : J, S ◁ c.ι.app j ≫ g = p j) ∧
    (∀ [HasLimit (exponentialDiagram M F)],
      PerceivesColimit M c ↔
        IsIso (limit.lift (exponentialDiagram M F) (restrictionCone M c))) ∧
    (Nonempty (IsColimit c) → PerceivesColimit M c) := by
  have : BraidedCategory E := BraidedCategory.ofCartesianMonoidalCategory
  have hA : PerceivesColimit M c ↔ UniqueStageExtension M F c := by
    constructor
    · intro hperc S p hcompat
      obtain ⟨t⟩ := hperc
      have hex : ∀ j : J, S ◁ c.ι.app j ≫ ((β_ c.pt S).inv ≫
          MonoidalClosed.uncurry (t.lift (coneOfCompatibleFamily M S p hcompat))) =
          p j := by
        intro j
        refine eq_of_curry_braiding_eq ?_
        have w1 : MonoidalClosed.curry ((β_ (F.obj j) S).hom ≫
                (S ◁ c.ι.app j ≫ ((β_ c.pt S).inv ≫ MonoidalClosed.uncurry
                  (t.lift (coneOfCompatibleFamily M S p hcompat)))))
            = MonoidalClosed.curry ((β_ c.pt S).hom ≫ ((β_ c.pt S).inv ≫
                MonoidalClosed.uncurry
                  (t.lift (coneOfCompatibleFamily M S p hcompat)))) ≫
                (MonoidalClosed.pre (c.ι.app j)).app M :=
          (curry_braiding_comp_pre_app _ _).symm
        have w2 : MonoidalClosed.curry ((β_ c.pt S).hom ≫ ((β_ c.pt S).inv ≫
                MonoidalClosed.uncurry
                  (t.lift (coneOfCompatibleFamily M S p hcompat)))) ≫
                (MonoidalClosed.pre (c.ι.app j)).app M
            = MonoidalClosed.curry (MonoidalClosed.uncurry
                  (t.lift (coneOfCompatibleFamily M S p hcompat))) ≫
                (MonoidalClosed.pre (c.ι.app j)).app M :=
          congrArg (· ≫ (MonoidalClosed.pre (c.ι.app j)).app M)
            (congrArg MonoidalClosed.curry (Iso.hom_inv_id_assoc _ _))
        have w3 : MonoidalClosed.curry (MonoidalClosed.uncurry
                  (t.lift (coneOfCompatibleFamily M S p hcompat))) ≫
                (MonoidalClosed.pre (c.ι.app j)).app M
            = t.lift (coneOfCompatibleFamily M S p hcompat) ≫
                (MonoidalClosed.pre (c.ι.app j)).app M :=
          congrArg (· ≫ (MonoidalClosed.pre (c.ι.app j)).app M)
            (MonoidalClosed.curry_uncurry _)
        have w4 : t.lift (coneOfCompatibleFamily M S p hcompat) ≫
                (MonoidalClosed.pre (c.ι.app j)).app M
            = MonoidalClosed.curry ((β_ (F.obj j) S).hom ≫ p j) :=
          t.fac _ (Opposite.op j)
        exact w1.trans (w2.trans (w3.trans w4))
      refine ⟨(β_ c.pt S).inv ≫
        MonoidalClosed.uncurry (t.lift (coneOfCompatibleFamily M S p hcompat)), hex, ?_⟩
      intro g' hg'
      refine eq_of_curry_braiding_eq ?_
      have e' : MonoidalClosed.curry ((β_ c.pt S).hom ≫ g') =
          t.lift (coneOfCompatibleFamily M S p hcompat) := by
        refine t.uniq (coneOfCompatibleFamily M S p hcompat) _ (fun k => ?_)
        have y1 : MonoidalClosed.curry ((β_ c.pt S).hom ≫ g') ≫
                (restrictionCone M c).π.app k
            = MonoidalClosed.curry ((β_ c.pt S).hom ≫ g') ≫
                (MonoidalClosed.pre (c.ι.app k.unop)).app M := rfl
        have y2 : MonoidalClosed.curry ((β_ c.pt S).hom ≫ g') ≫
                (MonoidalClosed.pre (c.ι.app k.unop)).app M
            = MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫
                (S ◁ c.ι.app k.unop ≫ g')) := curry_braiding_comp_pre_app _ _
        have y3 : MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫
                (S ◁ c.ι.app k.unop ≫ g'))
            = MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫ p k.unop) :=
          congrArg MonoidalClosed.curry
            (congrArg ((β_ (F.obj k.unop) S).hom ≫ ·) (hg' k.unop))
        have y4 : MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫ p k.unop)
            = (coneOfCompatibleFamily M S p hcompat).π.app k := rfl
        exact y1.trans (y2.trans (y3.trans y4))
      have ew : MonoidalClosed.curry ((β_ c.pt S).hom ≫ ((β_ c.pt S).inv ≫
          MonoidalClosed.uncurry (t.lift (coneOfCompatibleFamily M S p hcompat)))) =
          t.lift (coneOfCompatibleFamily M S p hcompat) := by
        refine t.uniq (coneOfCompatibleFamily M S p hcompat) _ (fun k => ?_)
        have z1 : MonoidalClosed.curry ((β_ c.pt S).hom ≫ ((β_ c.pt S).inv ≫
                  MonoidalClosed.uncurry
                    (t.lift (coneOfCompatibleFamily M S p hcompat)))) ≫
                  (restrictionCone M c).π.app k
            = MonoidalClosed.curry ((β_ c.pt S).hom ≫ ((β_ c.pt S).inv ≫
                  MonoidalClosed.uncurry
                    (t.lift (coneOfCompatibleFamily M S p hcompat)))) ≫
                  (MonoidalClosed.pre (c.ι.app k.unop)).app M := rfl
        have z2 : MonoidalClosed.curry ((β_ c.pt S).hom ≫ ((β_ c.pt S).inv ≫
                  MonoidalClosed.uncurry
                    (t.lift (coneOfCompatibleFamily M S p hcompat)))) ≫
                  (MonoidalClosed.pre (c.ι.app k.unop)).app M
            = MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫
                (S ◁ c.ι.app k.unop ≫ ((β_ c.pt S).inv ≫ MonoidalClosed.uncurry
                  (t.lift (coneOfCompatibleFamily M S p hcompat))))) :=
          curry_braiding_comp_pre_app _ _
        have z3 : MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫
                (S ◁ c.ι.app k.unop ≫ ((β_ c.pt S).inv ≫ MonoidalClosed.uncurry
                  (t.lift (coneOfCompatibleFamily M S p hcompat)))))
            = MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫ p k.unop) :=
          congrArg MonoidalClosed.curry
            (congrArg ((β_ (F.obj k.unop) S).hom ≫ ·) (hex k.unop))
        have z4 : MonoidalClosed.curry ((β_ (F.obj k.unop) S).hom ≫ p k.unop)
            = (coneOfCompatibleFamily M S p hcompat).π.app k := rfl
        exact z1.trans (z2.trans (z3.trans z4))
      rw [e', ew]
    · intro H
      exact ⟨IsLimit.mk (limitLiftOf M H) (limitLiftOf_fac M H) (limitLiftOf_uniq M H)⟩
  refine ⟨hA, ?_, ?_⟩
  · intro _
    have h := IsLimit.nonempty_isLimit_iff_isIso_lift (s := limit.cone _)
      (t := restrictionCone M c) (limit.isLimit _)
    simpa [PerceivesColimit, limit.isLimit_lift] using h
  · intro hc
    obtain ⟨hc⟩ := hc
    apply hA.mpr
    intro S p hcompat
    have t := isColimitOfPreserves (tensorLeft S) hc
    let pc : Cocone (F ⋙ tensorLeft S) :=
      { pt := M
        ι := { app := p
               naturality := by
                 intro i j f
                 change S ◁ F.map f ≫ p j = p i ≫ 𝟙 M
                 rw [Category.comp_id]
                 exact hcompat i j f } }
    refine ⟨t.desc pc, fun j => t.fac pc j, fun g hg => t.uniq pc g (fun j => hg j)⟩

end MathlibExt.Geometry.PerceivedColimitWanted
