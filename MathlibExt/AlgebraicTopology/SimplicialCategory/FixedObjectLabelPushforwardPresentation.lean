/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectLabelRestriction
import MathlibExt.AlgebraicTopology.SimplicialCategory.FixedObjectPresentations

/-!
# A presentation for label pushforward

For `a : A → O` and `C : FixedObjects A`, generators on `O` consist of source Hom simplices tagged
by both source labels and equalities specifying their images under `a`. Quotient free paths by the
source identity and composition relations. The map `a` may be noninjective: paths newly made
composable by relabelling are not assigned a source composite unless their edges are composable in
`C`.
-/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
open SimplicialQuiver

variable {A O : Type u} (a : A → O) (C : FixedObjects A)

/--
For target labels `x y : O` and simplex degree `q`, a generator consists of source labels `s,t : A`,
equalities `a s = x` and `a t = y`, and a simplex in `hom C s t`.
-/
structure Generator (x y : O) (q : SimplexCategoryᵒᵖ) where
  /--
  The source label in `A` of the tagged Hom generator.
  -/
  source : A
  /--
  The target label in `A` of the tagged Hom generator.
  -/
  target : A
  /--
  The equality identifying the image of the source label under `a` with the target label `x`.
  -/
  source_eq : a source = x
  /--
  The equality identifying the image of the target label under `a` with the target label `y`.
  -/
  target_eq : a target = y
  /--
  The degree-`q` simplex in the source Hom simplicial set between the two tagged source labels.
  -/
  simplex : (hom C source target).obj q

/--
For labels `x y : O`, the simplicial set of tagged source Hom generators with those images under
`a`.
-/
def generatedHom (x y : O) : SSet.{u} where
  obj q := Generator a C x y q
  map f := ↾fun g => ⟨g.source, g.target, g.source_eq, g.target_eq,
    (hom C g.source g.target).map f g.simplex⟩
  map_id q := by
    ext g
    rcases g with ⟨s, t, hs, ht, c⟩
    change Generator.mk s t hs ht ((hom C s t).map (𝟙 q) c) = Generator.mk s t hs ht c
    rw [(hom C s t).map_id]
    rfl
  map_comp f g := by
    ext c
    rcases c with ⟨s, t, hs, ht, c⟩
    change Generator.mk s t hs ht ((hom C s t).map (f ≫ g) c) =
      Generator.mk s t hs ht ((hom C s t).map g ((hom C s t).map f c))
    rw [(hom C s t).map_comp]
    rfl

/--
The simplicial quiver on `O` whose Hom objects are the tagged source Hom generators.
-/
def quiver : Data O := ⟨generatedHom a C⟩

/--
For source labels `s t : A`, the simplicial map inserting a Hom simplex as a generator with images
`a s` and `a t`.
-/
def inclusion (s t : A) : hom C s t ⟶ (quiver a C).Hom (a s) (a t) where
  app q := ↾fun c => ⟨s, t, rfl, rfl, c⟩
  naturality q r f := by ext c; rfl

/--
For source labels `s t : A`, the map inserting a Hom simplex as a length-one free path from `a s` to
`a t`.
-/
def freeSourceHom (s t : A) : hom C s t ⟶ freeHom (quiver a C) (a s) (a t) :=
  inclusion a C s t ≫ SimplicialQuiver.generator (quiver a C) (a s) (a t)

/--
The relation identifying a source identity generator at `s` with the empty path at `a s`.
-/
inductive UnitRelation : ∀ (q : SimplexCategoryᵒᵖ) (x y : O),
    Path (quiver a C) q x y → Path (quiver a C) q x y → Prop where
  | mk (q : SimplexCategoryᵒᵖ) (s : A) :
      UnitRelation q (a s) (a s)
        ((freeSourceHom a C s s).app q ((identityMap C s).app q PUnit.unit))
        (@Quiver.Path.nil O (quiverAt (quiver a C) q) (a s))

/--
The relation identifying the generator of a composite of source Hom simplices with the concatenation
of their image generators. Both edges must be composable in the source category `C`.
-/
inductive CompositionRelation : ∀ (q : SimplexCategoryᵒᵖ) (x y : O),
    Path (quiver a C) q x y → Path (quiver a C) q x y → Prop where
  | mk (q : SimplexCategoryᵒᵖ) (s t r : A)
      (f : (hom C s t).obj q) (g : (hom C t r).obj q) :
      CompositionRelation q (a s) (a r)
        ((freeSourceHom a C s r).app q ((compositionMap C s t r).app q (f, g)))
        (@Quiver.Path.comp O (quiverAt (quiver a C) q) (a s) (a t) (a r)
          ((freeSourceHom a C s t).app q f) ((freeSourceHom a C t r).app q g))

/--
The degreewise generating relation given by the disjunction of source identity and source
composition relations.
-/
def relations : Relations (quiver a C) := fun q x y p r =>
  UnitRelation a C q x y p r ∨ CompositionRelation a C q x y p r

/--
The simplicial category labelled by `O` presented by the tagged generators and source identity and
composition relations.
-/
abbrev object : FixedObjects O := Presentations.object (quiver a C) (relations a C)

/--
For source labels `s t : A`, the map from `hom C s t` to the presented Hom between `a s` and `a t`.
-/
def unitHom (s t : A) : hom C s t ⟶ hom (object a C) (a s) (a t) :=
  inclusion a C s t ≫ Presentations.generator (quiver a C) (relations a C) (a s) (a t)

private theorem unitHom_identity (s : A) :
    identityMap C s ≫ unitHom a C s s = identityMap (object a C) (a s) := by
  ext q c
  cases c
  exact Presentations.relation_eq (quiver a C) (relations a C) q (a s) (a s) _ _
    (Or.inl (UnitRelation.mk (a := a) (C := C) q s))

private theorem unitHom_composition (s t r : A) :
    compositionMap C s t r ≫ unitHom a C s r =
      (unitHom a C s t ⊗ₘ unitHom a C t r) ≫
        compositionMap (object a C) (a s) (a t) (a r) := by
  ext q c
  rcases c with ⟨f, g⟩
  exact Presentations.relation_eq (quiver a C) (relations a C) q (a s) (a r) _ _
    (Or.inr (CompositionRelation.mk (a := a) (C := C) q s t r f g))

/--
The fixed-label enriched functor from `C` to the restriction of its presented pushforward along `a`,
induced by the source Hom generators.
-/
def unit : C ⟶ LabelRestriction.object a (object a C) :=
  ofHomMaps (unitHom a C) (unitHom_identity a C) (unitHom_composition a C)

/--
For source labels `s t : A`, the Hom map of the pushforward unit is `unitHom a C s t`.
-/
@[simp]
theorem homMap_unit (s t : A) : homMap (unit a C) s t = unitHom a C s t :=
  homMap_ofHomMaps _ _ _ s t

end CategoryTheory.SimplicialEnrichment.FixedObjects.LabelPushforward
