/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
import MathlibExt.AlgebraicTopology.SimplicialCategory.FreeEvaluation

/-!
# Simplicial categories presented by path relations

For a simplicial quiver `Q` on `O : Type u`, close a family of degreewise path relations under
equivalence, concatenation, and simplicial operators. Quotient each free-path Hom simplicial set by
this closure to obtain an enrichment with object type `O`. An interpretation in any target
simplicial enrichment descends when its path evaluation identifies every generating related pair.
-/

noncomputable section
universe u v
open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

namespace CategoryTheory.SimplicialQuiver

variable {O : Type u} (Q : Data O)

/--
For a simplicial quiver `Q`, a family of binary relations on paths at each simplex degree and
ordered pair of objects.
-/
abbrev Relations := ∀ (n : SimplexCategoryᵒᵖ) (x y : O), Path Q n x y → Path Q n x y → Prop

/--
For path relations `R`, the least equivalence relation compatible with path concatenation and
simplicial operators that contains every `R`-related pair.
-/
inductive Closure (R : Relations Q) :
    ∀ {n : SimplexCategoryᵒᵖ} {x y : O}, Path Q n x y → Path Q n x y → Prop
  | relation {n x y} {p q : Path Q n x y} : R n x y p q → Closure R p q
  | refl {n x y} (p : Path Q n x y) : Closure R p p
  | symm {n x y} {p q : Path Q n x y} : Closure R p q → Closure R q p
  | trans {n x y} {p q r : Path Q n x y} : Closure R p q → Closure R q r → Closure R p r
  | comp {n x y z} {p p' : Path Q n x y} {q q' : Path Q n y z} :
      Closure R p p' → Closure R q q' →
      Closure R (@Quiver.Path.comp O (quiverAt Q n) x y z p q)
        (@Quiver.Path.comp O (quiverAt Q n) x y z p' q')
  | operator {n m x y} (f : n ⟶ m) {p q : Path Q n x y} :
      Closure R p q → Closure R (mapPath Q f p) (mapPath Q f q)

variable {Q}

/--
For relations `R`, a simplex degree `n`, and objects `x y : O`, the setoid on paths defined by the
generated congruence.
-/
def congruence (R : Relations Q) (n : SimplexCategoryᵒᵖ) (x y : O) : Setoid (Path Q n x y) where
  r := Closure Q R
  iseqv := ⟨Closure.refl, Closure.symm, Closure.trans⟩

/--
For relations `R` and objects `x y : O`, the simplicial set of free paths from `x` to `y` modulo the
generated congruence.
-/
def presentedHom (R : Relations Q) (x y : O) : SSet.{u} where
  obj n := _root_.Quotient (congruence R n x y)
  map f := ↾_root_.Quotient.map (mapPath Q f) (fun _ _ h => Closure.operator f h)
  map_id n := by
    ext a
    induction a using _root_.Quotient.inductionOn with
    | h p =>
        change _root_.Quotient.mk _ (mapPath Q (𝟙 n) p) = _root_.Quotient.mk _ p
        rw [mapPath_id]
  map_comp f g := by
    ext a
    induction a using _root_.Quotient.inductionOn with
    | h p =>
        change _root_.Quotient.mk _ (mapPath Q (f ≫ g) p) =
          _root_.Quotient.mk _ (mapPath Q g (mapPath Q f p))
        rw [mapPath_comp]

/--
For relations `R` and objects `x y : O`, the simplicial quotient map from the free-path Hom to the
presented Hom.
-/
def quotientHom (R : Relations Q) (x y : O) : freeHom Q x y ⟶ presentedHom R x y where
  app n := ↾_root_.Quotient.mk (congruence R n x y)
  naturality n m f := by ext p; rfl

/--
For relations `R` and object `x : O`, the enriched identity represented by the empty path at `x`.
-/
def presentedId (R : Relations Q) (x : O) : 𝟙_ SSet.{u} ⟶ presentedHom R x x where
  app n := ↾fun _ => _root_.Quotient.mk _ (@Quiver.Path.nil O (quiverAt Q n) x)
  naturality n m f := by ext p; rfl

/--
For relations `R` and objects `x y z : O`, the composition map on quotient Hom simplicial sets
induced by path concatenation.
-/
def presentedComp (R : Relations Q) (x y z : O) :
    presentedHom R x y ⊗ presentedHom R y z ⟶ presentedHom R x z where
  app n := ↾fun p => _root_.Quotient.map₂
    (@Quiver.Path.comp O (quiverAt Q n) x y z)
    (fun _ _ h _ _ k => Closure.comp h k) p.1 p.2
  naturality n m f := by
    ext p
    obtain ⟨a, b⟩ := p
    induction a using _root_.Quotient.inductionOn with
    | h a =>
        induction b using _root_.Quotient.inductionOn with
        | h b =>
            change _root_.Quotient.mk _ (@Quiver.Path.comp O (quiverAt Q m) x y z
              (mapPath Q f a) (mapPath Q f b)) =
                _root_.Quotient.mk _ (mapPath Q f (@Quiver.Path.comp O (quiverAt Q n) x y z a b))
            exact congrArg (fun p : Path Q m x z => _root_.Quotient.mk (congruence R m x z) p)
              (@Prefunctor.mapPath_comp O (quiverAt Q n) O (quiverAt Q m)
                (operator Q f) x y a z b).symm

/--
For relations `R`, the simplicial enrichment on `O` with quotient Hom objects, empty-path
identities, and concatenation-induced composition.
-/
@[instance_reducible]
def presentedEnrichment (R : Relations Q) : EnrichedCategory SSet.{u} O where
  Hom := presentedHom R
  id := presentedId R
  comp := presentedComp R
  id_comp x y := by
    ext n a
    induction a using _root_.Quotient.inductionOn with
    | h p =>
        exact congrArg (fun p : Path Q n x y => _root_.Quotient.mk (congruence R n x y) p)
          (@Quiver.Path.nil_comp O (quiverAt Q n) x y p)
  comp_id x y := by
    ext n a
    induction a using _root_.Quotient.inductionOn with
    | h p =>
        exact congrArg (fun p : Path Q n x y => _root_.Quotient.mk (congruence R n x y) p)
          (@Quiver.Path.comp_nil O (quiverAt Q n) x y p)
  assoc w x y z := by
    ext n a
    obtain ⟨a, b, c⟩ := a
    induction a using _root_.Quotient.inductionOn with
    | h a =>
        induction b using _root_.Quotient.inductionOn with
        | h b =>
            induction c using _root_.Quotient.inductionOn with
            | h c =>
                change _root_.Quotient.mk _ (@Quiver.Path.comp O (quiverAt Q n) w y z
                  (@Quiver.Path.comp O (quiverAt Q n) w x y a b) c) =
                    _root_.Quotient.mk _ (@Quiver.Path.comp O (quiverAt Q n) w x z a
                      (@Quiver.Path.comp O (quiverAt Q n) x y z b c))
                exact congrArg (fun p : Path Q n w z => _root_.Quotient.mk (congruence R n w z) p)
                  (@Quiver.Path.comp_assoc O (quiverAt Q n) w x y z a b c)

/--
For relations `R`, bundle the presented enrichment as a simplicial category with object type `O`.
-/
def presented (R : Relations Q) : EnrichedCat SSet.{u} := by
  letI := presentedEnrichment R
  exact EnrichedCat.of SSet.{u} O

variable {C : Type v} [EnrichedCategory SSet.{u} C]

/--
For an interpretation `I` whose path evaluation identifies every `R`-related pair, it also
identifies every pair in the equivalence, composition, and simplicial-operator closure of `R`.
-/
theorem Interpretation.evalPath_congruent (I : Interpretation Q C) (R : Relations Q)
    (hR : ∀ n x y p q, R n x y p q → I.evalPath n p = I.evalPath n q)
    {n : SimplexCategoryᵒᵖ} {x y : O} {p q : Path Q n x y} (h : Closure Q R p q) :
    I.evalPath n p = I.evalPath n q := by
  induction h with
  | relation h => exact hR _ _ _ _ _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk
  | comp h k ih jk => rw [I.evalPath_comp, I.evalPath_comp, ih, jk]
  | operator f h ih => rw [I.evalPath_naturality, I.evalPath_naturality, ih]

/--
For an interpretation `I` in a target simplicial enrichment whose path evaluation identifies every
`R`-related pair, the induced map from the presented Hom at `x y` to the Hom between `I.obj x` and
`I.obj y`.
-/
def Interpretation.descendHom (I : Interpretation Q C) (R : Relations Q)
    (hR : ∀ n x y p q, R n x y p q → I.evalPath n p = I.evalPath n q) (x y : O) :
    presentedHom R x y ⟶ I.obj x ⟶[SSet.{u}] I.obj y where
  app n := ↾_root_.Quotient.lift (I.evalPath n) (fun _ _ h => I.evalPath_congruent R hR h)
  naturality n m f := by
    ext a
    induction a using _root_.Quotient.inductionOn with
    | h p => exact I.evalPath_naturality f p

/--
For an interpretation `I` in a target simplicial enrichment whose path evaluation identifies every
`R`-related pair, the enriched functor from the presentation with object function `I.obj` and Hom
maps induced by path evaluation.
-/
def Interpretation.descend (I : Interpretation Q C) (R : Relations Q)
    (hR : ∀ n x y p q, R n x y p q → I.evalPath n p = I.evalPath n q) :
    letI := presentedEnrichment R
    EnrichedFunctor SSet.{u} O C := by
  letI := presentedEnrichment R
  exact {
    obj := I.obj
    map := I.descendHom R hR
    map_id := fun x => by ext n p; exact I.evalPath_nil n x
    map_comp := fun x y z => by
      ext n a
      obtain ⟨a, b⟩ := a
      induction a using _root_.Quotient.inductionOn with
      | h a =>
          induction b using _root_.Quotient.inductionOn with
          | h b => exact I.evalPath_comp n a b }

/--
For a relation-respecting interpretation `I`, the quotient Hom map followed by the descended Hom map
equals the free-path evaluation map `I.evalHom x y`.
-/
theorem Interpretation.quotient_descend (I : Interpretation Q C) (R : Relations Q)
    (hR : ∀ n x y p q, R n x y p q → I.evalPath n p = I.evalPath n q) (x y : O) :
    quotientHom R x y ≫ I.descendHom R hR x y = I.evalHom x y := by ext n p; rfl

end CategoryTheory.SimplicialQuiver
