/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import Mathlib.CategoryTheory.Bicategory.Coherence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.MapReplacement

/-!
# Canonical right-biased local path evaluation

The complete Mathlib free bicategory on the actual generating quiver
supports the prescribed nonempty right association, with no inserted
identity in a singleton. Its structural comparison cells give a native
pseudofunctor on the actual path category. Their coherence is the real
free-bicategory coherence theorem.

An arbitrary weak empty value with its actual identity comparison is
then substituted by an explicit isomorphism gauge. This retains the
weak value and derives every native pseudofunctor law. It assumes no
equality for a resulting evaluator and no tricategorical admissibility
or three-cell uniqueness.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.PrescribedPathEvaluation

open Category Bicategory Quiver

universe uQ vQ uB vB wB

variable {Q : Type uQ} [hQ : Quiver.{vQ} Q]

/-- Give an original object its actual path-category type before any native operation. -/
def pathObj (a : Q) : Paths Q := a

/-- Read the same original object with its literal generating-object type. -/
def pathPoint (a : Paths Q) : Q := a

/-- The same original object in the actual locally discrete path category. -/
def locObj (a : Q) : LocallyDiscrete (Paths Q) := ⟨pathObj a⟩

/-- Read an actual native path object with its original generating-object type. -/
def pathObject (a : LocallyDiscrete (Paths Q)) : Q := pathPoint a.as

/-- The same original generating object with its literal complete free-source type. -/
def formalObj (a : Q) : FreeBicategory Q := a

/--
Recover a quiver vertex from its path object. The input quiver is retained in the path
evaluation interface, although this object identity needs only its vertices.
-/
theorem pathPoint_pathObj {Q : Type uQ} [_hQ : Quiver.{vQ} Q] (a : Q) :
    pathPoint (Q := Q) (pathObj (Q := Q) a) = a := rfl

/--
Recover a path object from its underlying quiver vertex. The input quiver is retained in the
path evaluation interface, although this object identity needs only its vertices.
-/
theorem pathObj_pathPoint {Q : Type uQ} [_hQ : Quiver.{vQ} Q] (a : Paths Q) :
    pathObj (Q := Q) (pathPoint (Q := Q) a) = a := rfl

/--
Recover a quiver vertex from its locally discrete path object. The input quiver is retained in
the path evaluation interface, although this object identity needs only its vertices.
-/
theorem pathObject_locObj {Q : Type uQ} [_hQ : Quiver.{vQ} Q] (a : Q) :
    pathObject (Q := Q) (locObj (Q := Q) a) = a := rfl

/--
Recover a locally discrete path object from its underlying quiver vertex. The input quiver is
retained in the path evaluation interface, although this object identity needs only its
vertices.
-/
theorem locObj_pathObject {Q : Type uQ} [_hQ : Quiver.{vQ} Q] (a : LocallyDiscrete (Paths Q)) :
    locObj (Q := Q) (pathObject (Q := Q) a) = a := rfl

/-- The original path-category bicategory with its generating quiver fixed. -/
abbrev pathBicategory : Bicategory (LocallyDiscrete (Paths Q)) :=
  @CategoryTheory.locallyDiscreteBicategory (Paths Q) (@Paths.categoryPaths Q hQ)

/-- The original complete free bicategory, using that same generating quiver. -/
abbrev formalBicategory : Bicategory (FreeBicategory Q) := @FreeBicategory.bicategory Q hQ

/-- The actual complete free one-cell carrier, not a length quotient. -/
abbrev FormalHom (a b : Q) := @FreeBicategory.Hom Q hQ a b

/-- The free bicategory hom category of formal paths between the prescribed source objects. -/
local instance formalCategory (a b : Q) : Category ((@FormalHom Q hQ) a b) :=
  @FreeBicategory.homCategory Q hQ
    (formalObj a) (formalObj b)

/-- The same original free hom dictionary at genuinely native free-object binders. -/
local instance formalNativeCategory (a b : FreeBicategory Q) :
    Category (@Quiver.Hom (FreeBicategory Q) (@formalBicategory Q hQ).toQuiver a b) :=
  (@formalBicategory Q hQ).homCategory a b

-- This is the proved coherence instance on the original free source only.
local instance formalThin (a b : Q) : Quiver.IsThin ((@FormalHom Q hQ) a b) :=
  @FreeBicategory.locally_thin Q hQ
    (formalObj a) (formalObj b)

/-- Mathlib's same complete-source coherence, at the actual native free binders. -/
local instance formalNativeThin (a b : FreeBicategory Q) :
    Quiver.IsThin (@Quiver.Hom (FreeBicategory Q) (@formalBicategory Q hQ).toQuiver a b) :=
  @FreeBicategory.locally_thin Q hQ a b

/-- The original free left unitor, with its full raw generating-object type. -/
def formalLeftUnitor {a b : Q} (f : (@FormalHom Q hQ) a b) :
    @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b)
      ((@FreeBicategory.Hom.comp Q hQ a a b) (.id a) f) f :=
  @Bicategory.leftUnitor (FreeBicategory Q) (@formalBicategory Q hQ)
    (formalObj a) (formalObj b) f

/-- The original free right unitor, with the same actual full source dictionary. -/
def formalRightUnitor {a b : Q} (f : (@FormalHom Q hQ) a b) :
    @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b)
      ((@FreeBicategory.Hom.comp Q hQ a b b) f (.id b)) f :=
  @Bicategory.rightUnitor (FreeBicategory Q) (@formalBicategory Q hQ)
    (formalObj a) (formalObj b) f

/-- The original full free associator at the original generating-object endpoints. -/
def formalAssociator {a b c d : Q} (f : (@FormalHom Q hQ) a b)
    (g : (@FormalHom Q hQ) b c) (h : (@FormalHom Q hQ) c d) :
    @Iso ((@FormalHom Q hQ) a d) (@formalCategory Q hQ a d)
      (.comp (.comp f g) h) (.comp f (.comp g h)) :=
  @Bicategory.associator (FreeBicategory Q) (@formalBicategory Q hQ)
    (formalObj a) (formalObj b) (formalObj c) (formalObj d) f g h

/-- The original native free right whisker, with a complete raw two-cell type. -/
def formalWhiskerRight {a b c : Q} {f g : (@FormalHom Q hQ) a b}
    (η : @Quiver.Hom ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b).toQuiver f g)
    (h : (@FormalHom Q hQ) b c) :
    @Quiver.Hom ((@FormalHom Q hQ) a c) (@formalCategory Q hQ a c).toQuiver
      (.comp f h) (.comp g h) :=
  @Bicategory.whiskerRight (FreeBicategory Q) (@formalBicategory Q hQ)
    (formalObj a) (formalObj b) (formalObj c) f g η h

/-- The same complete native free whiskering Iso, retaining both original directions. -/
def formalWhiskerRightIso {a b c : Q} {f g : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g)
    (h : (@FormalHom Q hQ) b c) :
    @Iso ((@FormalHom Q hQ) a c) (@formalCategory Q hQ a c) (.comp f h) (.comp g h) :=
  @whiskerRightIso (FreeBicategory Q) (@formalBicategory Q hQ)
    (formalObj a) (formalObj b) (formalObj c) f g I h

/-- Prefix a final free cell by the original right-biased sequence of generating arrows. -/
def formalAux : ∀ {a b c : Q}, (@Quiver.Path Q hQ) a b → (@FormalHom Q hQ) b c → (@FormalHom Q hQ) a c
  | _, _, _, .nil, η => η
  | _, _, _, .cons p f, η =>
      formalAux p ((@FreeBicategory.Hom.comp Q hQ _ _ _) ((@FreeBicategory.Hom.of Q hQ _ _) f) η)

/-- Empty prefixing leaves the same full free one-cell. -/
theorem formalAux_nil {a b : Q} (η : (@FormalHom Q hQ) a b) :
    formalAux (Q := Q) (Path.nil : (@Quiver.Path Q hQ) a a) η = η := by
  simp only [formalAux]

/-- The original nonempty prefix equation at the fixed generating quiver. -/
theorem formalAux_cons {a b c d : Q} (p : (@Quiver.Path Q hQ) a b)
    (f : @Quiver.Hom Q hQ b c) (η : (@FormalHom Q hQ) c d) :
    formalAux (Q := Q) (p.cons f) η =
      formalAux (Q := Q) p ((@FreeBicategory.Hom.comp Q hQ _ _ _) (.of f) η) := by
  simp only [formalAux]

/-- The formal standard value has a unit only in the empty case. -/
def formalStandard : ∀ {a b : Q}, (@Quiver.Path Q hQ) a b → (@FormalHom Q hQ) a b
  | a, _, .nil => (@FreeBicategory.Hom.id Q hQ) a
  | _, _, .cons p f => formalAux (Q := Q) p ((@FreeBicategory.Hom.of Q hQ _ _) f)

/-- The formal empty value is exactly the original free identity. -/
theorem formalStandard_nil (a : Q) :
    formalStandard (Q := Q) (Path.nil : (@Quiver.Path Q hQ) a a) =
      (@FreeBicategory.Hom.id Q hQ) a := by
  simp only [formalStandard]

/-- The formal nonempty value has exactly its original right-biased prefix. -/
theorem formalStandard_cons {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    (f : @Quiver.Hom Q hQ b c) :
    formalStandard (Q := Q) (p.cons f) =
      formalAux (Q := Q) p ((@FreeBicategory.Hom.of Q hQ _ _) f) := by
  simp only [formalStandard]

/-- A generating singleton keeps its literal original free generator. -/
theorem formalStandard_toPath {a b : Q} (f : @Quiver.Hom Q hQ a b) :
    formalStandard (Q := Q) f.toPath = (@FreeBicategory.Hom.of Q hQ _ _) f := by
  simp only [Quiver.Hom.toPath, formalStandard_cons, formalAux_nil]

/-- Two generating arrows keep the literal original binary free cell. -/
theorem formalStandard_pair {a b c : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) :
    formalStandard (Q := Q) (f.toPath.cons g) =
      (@FreeBicategory.Hom.comp Q hQ _ _ _) (.of f) (.of g) := by
  simp only [Quiver.Hom.toPath, formalStandard_cons, formalAux_cons, formalAux_nil]

/-- Prefixing respects the actual path concatenation. -/
theorem formalAux_comp {a b c d : Q} (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c)
    (η : (@FormalHom Q hQ) c d) :
    formalAux (Q := Q) (p.comp q) η =
      formalAux (Q := Q) p (formalAux (Q := Q) q η) := by
  induction q generalizing d with
  | nil => simp only [Path.comp_nil, formalAux]
  | cons q f ih =>
    simpa only [Path.comp_cons, formalAux] using
      ih ((@FreeBicategory.Hom.comp Q hQ _ _ _) (.of f) η)

/-- The concrete free comparison between standard prefix evaluation and local composition. -/
def formalPrefixComparison : ∀ {a b c : Q} (p : (@Quiver.Path Q hQ) a b) (η : (@FormalHom Q hQ) b c),
    @Iso ((@FormalHom Q hQ) a c) (@formalCategory Q hQ a c)
      (formalAux (Q := Q) p η)
      ((@FreeBicategory.Hom.comp Q hQ _ _ _) (formalStandard (Q := Q) p) η)
  | a, _, c, .nil, η => by
      have hSource := formalAux_nil (Q := Q) η
      have hTarget := congrArg
        (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η) (formalStandard_nil (Q := Q) a)
      exact Eq.mpr
        (congrArg₂ (fun x y : (@FormalHom Q hQ) a c =>
          @Iso _ (@formalCategory Q hQ a c) x y) hSource hTarget)
        (formalLeftUnitor (Q := Q) η).symm
  | a, _, d, .cons p f, η => by
      have hSource := formalAux_cons (Q := Q) p f η
      have hTarget := congrArg
        (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η) (formalStandard_cons (Q := Q) p f)
      exact Eq.mpr
        (congrArg₂ (fun x y : (@FormalHom Q hQ) a d =>
          @Iso _ (@formalCategory Q hQ a d) x y) hSource hTarget)
        (formalPrefixComparison p
          ((@FreeBicategory.Hom.comp Q hQ _ _ _) (.of f) η) ≪≫
          (formalAssociator (Q := Q) (formalStandard (Q := Q) p) (.of f) η).symm ≪≫
          formalWhiskerRightIso (Q := Q) (formalPrefixComparison p (.of f)).symm η)

/-- The complete concatenated source value has its original standard second-slot value. -/
theorem formalStandard_comp_cons {a b c d : Q}
    (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c)
    (f : @Quiver.Hom Q hQ c d) :
    formalStandard (Q := Q) (p.comp (q.cons f)) =
      formalAux (Q := Q) p (formalStandard (Q := Q) (q.cons f)) := by
  simp only [Path.comp_cons, formalStandard_cons, formalAux_comp]

/-- The canonical free compositor uses actual structural cells at every original path. -/
def formalConcatComparison {a b : Q} (p : (@Quiver.Path Q hQ) a b) :
    ∀ {c : Q} (q : (@Quiver.Path Q hQ) b c),
      @Iso ((@FormalHom Q hQ) a c) (@formalCategory Q hQ a c)
        (formalStandard (Q := Q) (p.comp q))
        ((@FreeBicategory.Hom.comp Q hQ _ _ _) (formalStandard (Q := Q) p) (formalStandard (Q := Q) q))
  | _, .nil => by
      change formalStandard (Q := Q) p ≅
        (@FreeBicategory.Hom.comp Q hQ _ _ _)
          (formalStandard (Q := Q) p) (@FreeBicategory.Hom.id Q hQ b)
      exact (formalRightUnitor (Q := Q) (formalStandard (Q := Q) p)).symm
  | _, .cons q f =>
      eqToIso (formalStandard_comp_cons (Q := Q) p q f) ≪≫
        formalPrefixComparison (Q := Q) p (formalStandard (Q := Q) (q.cons f))

/-- Two original generators have the identity compositor in the actual free source. -/
theorem formalConcatComparison_singletons {a b c : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) :
    formalConcatComparison (Q := Q) f.toPath g.toPath =
      (by
        simpa only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
        formalStandard_cons, formalAux_cons, formalAux_nil] using
          (Iso.refl ((@FreeBicategory.Hom.comp Q hQ _ _ _) (.of f) (.of g)))) := by
  apply Iso.ext
  exact Subsingleton.elim _ _

/-- Prefixing a pair by one generator has its literal identity free compositor. -/
theorem formalConcatComparison_singleton_pair {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) (h : @Quiver.Hom Q hQ c d) :
    formalConcatComparison (Q := Q) f.toPath (g.toPath.cons h) =
      (by
        simpa only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
        formalStandard_cons, formalAux_cons, formalAux_nil] using
          (Iso.refl ((@FreeBicategory.Hom.comp Q hQ _ _ _) (.of f)
            (.comp (.of g) (.of h))))) := by
  apply Iso.ext
  exact Subsingleton.elim _ _

/-- A pair followed by one generator retains the actual free inverse associator. -/
theorem formalConcatComparison_pair_singleton {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) (h : @Quiver.Hom Q hQ c d) :
    formalConcatComparison (Q := Q) (f.toPath.cons g) h.toPath =
      (by
        simpa only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
        formalStandard_cons, formalAux_cons, formalAux_nil] using
          (formalAssociator (Q := Q)
            ((@FreeBicategory.Hom.of Q hQ _ _) f) ((@FreeBicategory.Hom.of Q hQ _ _) g)
            ((@FreeBicategory.Hom.of Q hQ _ _) h)).symm) := by
  apply Iso.ext
  exact Subsingleton.elim _ _

/-- The literal original path as an arrow of its locally discrete category. -/
def toLoc {a b : Q} (p : (@Quiver.Path Q hQ) a b) :
    @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver
      (locObj (Q := Q) a)
      (locObj (Q := Q) b) := ⟨p⟩

/-- The same actual source identity has the original empty-path representation. -/
theorem toLoc_nil (a : Q) :
    toLoc (Q := Q) (Path.nil : (@Quiver.Path Q hQ) a a) =
      @CategoryStruct.id (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toCategoryStruct
        (locObj (Q := Q) a) := rfl

/-- The same native source composite retains the original concatenated path. -/
theorem toLoc_comp {a b c : Q} (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c) :
    @CategoryStruct.comp (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toCategoryStruct
      (locObj (Q := Q) a) (locObj (Q := Q) b) (locObj (Q := Q) c)
      (toLoc (Q := Q) p) (toLoc (Q := Q) q) = toLoc (Q := Q) (p.comp q) := rfl

/-- Read the same original path through the path-category synonym, with its generating quiver fixed. -/
def underlyingPath {a b : LocallyDiscrete (Paths Q)}
    (f : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver a b) :
    (@Quiver.Path Q hQ) (pathObject (Q := Q) a) (pathObject (Q := Q) b) := f.as

/-- The typed original path and its same native source arrow round-trip literally. -/
theorem toLoc_underlyingPath {a b : LocallyDiscrete (Paths Q)}
    (f : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver a b) :
    toLoc (Q := Q) (underlyingPath (Q := Q) f) = f := rfl

/-- Unwrapping the same native source identity gives the original empty path. -/
theorem underlyingPath_id (a : LocallyDiscrete (Paths Q)) :
    underlyingPath (Q := Q)
      (@CategoryStruct.id (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toCategoryStruct a) =
      (Path.nil : (@Quiver.Path Q hQ) (pathObject (Q := Q) a) (pathObject (Q := Q) a)) := rfl

/-- Unwrapping the same source composite gives the original path concatenation. -/
theorem underlyingPath_comp {a b c : LocallyDiscrete (Paths Q)}
    (f : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver a b)
    (g : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver b c) :
    underlyingPath (Q := Q)
      (@CategoryStruct.comp (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toCategoryStruct a b c f g) =
      (underlyingPath (Q := Q) f).comp (underlyingPath (Q := Q) g) := rfl

/-- The original path equality supplies the actual free equality cell. -/
def formalMap₂ {a b : LocallyDiscrete (Paths Q)}
    {f g : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver a b}
    (η : @Quiver.Hom
      (@Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver a b)
      ((@pathBicategory Q hQ).homCategory a b).toQuiver f g) :
    @Quiver.Hom ((@FormalHom Q hQ) (pathObject (Q := Q) a) (pathObject (Q := Q) b))
      (@formalCategory Q hQ (pathObject (Q := Q) a) (pathObject (Q := Q) b)).toQuiver
      (formalStandard (Q := Q) (underlyingPath (Q := Q) f))
      (formalStandard (Q := Q) (underlyingPath (Q := Q) g)) :=
  eqToHom (congrArg (@formalStandard Q hQ (pathObject (Q := Q) a) (pathObject (Q := Q) b))
    (congrArg (@underlyingPath Q hQ a b)
      (@LocallyDiscrete.eq_of_hom (Paths Q) (@Paths.categoryPaths Q hQ).toCategoryStruct a b f g η)))

/-- The prescribed formal association is a real native pseudofunctor into the complete free bicategory. -/
def formalPseudofunctor :
    @Pseudofunctor (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ)
      (FreeBicategory Q) (@formalBicategory Q hQ) where
  obj a := formalObj (Q := Q) (pathObject (Q := Q) a)
  map f := formalStandard (Q := Q) (underlyingPath (Q := Q) f)
  map₂ := @formalMap₂ Q hQ
  map₂_id := by intro a b f; exact Subsingleton.elim _ _
  map₂_comp := by intro a b f g h η θ; exact Subsingleton.elim _ _
  mapId a := Iso.refl ((@FreeBicategory.Hom.id Q hQ) (pathObject (Q := Q) a))
  mapComp f g := formalConcatComparison (Q := Q) (underlyingPath (Q := Q) f) (underlyingPath (Q := Q) g)
  map₂_whisker_left := by intro a b c f g h η; exact Subsingleton.elim _ _
  map₂_whisker_right := by intro a b c f g η h; exact Subsingleton.elim _ _
  map₂_associator := by intro a b c d f g h; exact Subsingleton.elim _ _
  map₂_left_unitor := by intro a b f; exact Subsingleton.elim _ _
  map₂_right_unitor := by intro a b f; exact Subsingleton.elim _ _

universe uCast

universe uTransport vTransport uMapped vMapped

/-- An identity Type transport keeps its complete value after abstract endpoint elimination. -/
private theorem type_mpr_sameValue {α : Sort uCast} (e : α = α) (x : α) : Eq.mpr e x = x := by
  have h : e = (rfl : α = α) := Subsingleton.elim _ _
  cases h
  rfl

/-- A transported complete value has the same heterogeneous value before its Type is reindexed. -/
private theorem heq_mpr_wholeValue {α β : Sort uCast} (e : α = β) (x : β) :
    HEq (Eq.mpr e x) x := by
  cases e
  rfl

/-- Both actual endpoint equalities recover the complete Iso from its genuine whole-value HEq. -/
private theorem iso_mpr_of_wholeHEq {C : Type uTransport} [Category.{vTransport} C]
    {x x' y y' : C} (hx : x = x') (hy : y = y') (I : x ≅ y) (J : x' ≅ y')
    (h : HEq I J) :
    I = Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) J := by
  subst x'
  subst y'
  exact (eq_of_heq h).trans (type_mpr_sameValue _ J).symm

/-- Actual source and target bookends describe the entire endpoint-transported Iso. -/
private theorem iso_mpr_actual_bookends {C : Type uTransport} [Category.{vTransport} C]
    {x x' y y' : C} (hx : x = x') (hy : y = y') (I : x' ≅ y') :
    Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) I =
      eqToIso hx ≪≫ I ≪≫ (eqToIso hy).symm := by
  subst x'
  subst y'
  simp only [type_mpr_sameValue, eqToIso_refl, Iso.refl_trans, Iso.trans_refl, Iso.refl_symm]

/-- Composition of the two actual source and target frames preserves the complete middle Iso. -/
private theorem composeCompleteIsoBooks {C : Type uTransport} [Category.{vTransport} C]
    {x x1 x2 y y1 y2 : C} (hx : x = x1) (hy : y = y1)
    (h1 : x1 = x2) (h2 : y1 = y2) (I : x2 ≅ y2) :
    eqToIso hx ≪≫ (eqToIso h1 ≪≫ I ≪≫ (eqToIso h2).symm) ≪≫ (eqToIso hy).symm =
      eqToIso (hx.trans h1) ≪≫ I ≪≫ (eqToIso (hy.trans h2)).symm := by
  subst x1
  subst x2
  subst y1
  subst y2
  simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]

/-- The same complete transported reflexive Iso is the actual endpoint equality Iso. -/
private theorem iso_mpr_refl_eqToIso {C : Type uTransport} [Category.{vTransport} C]
    {x y z : C} (hx : x = z) (hy : y = z) :
    Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) (Iso.refl z) =
      eqToIso (hx.trans hy.symm) := by
  subst x
  subst y
  simp only [type_mpr_sameValue, eqToIso_refl]

/-- Append the actual target-value equality to a complete bookended Iso. -/
private theorem appendCompleteTargetBookend {C : Type uTransport} [Category.{vTransport} C]
    {x x' y y' z : C} (hx : x = x') (hy : y = z) (hy' : y' = z) (I : x' ≅ z) :
    (eqToIso hx ≪≫ I ≪≫ (eqToIso hy).symm) ≪≫ eqToIso (hy.trans hy'.symm) =
      eqToIso hx ≪≫ I ≪≫ (eqToIso hy').symm := by
  subst x
  subst y
  subst y'
  simp only [eqToIso_refl, Iso.refl_trans, Iso.trans_refl, Iso.refl_symm]

/-- Reassociate the complete middle Iso word at an abstract Category before introducing native values. -/
private theorem flattenCompleteIsoWord {C : Type uTransport} [Category.{vTransport} C]
    {a b c d e f : C} (A : a ≅ b) (B : b ≅ c) (I : c ≅ d) (D : d ≅ e) (E : e ≅ f) :
    A ≪≫ (B ≪≫ I) ≪≫ D ≪≫ E = A ≪≫ B ≪≫ I ≪≫ D ≪≫ E := by
  simp only [Iso.trans_assoc]

/-- Substitute the same entire middle Iso before any native endpoint values are applied. -/
private theorem replaceCompleteIsoMiddle {C : Type uTransport} [Category.{vTransport} C]
    {a b c d e f g : C} (A : a ≅ b) (B : b ≅ c) (M : c ≅ d) (W : d ≅ e)
    (E : c ≅ f) (N : f ≅ e) (T : e ≅ g) (h : M ≪≫ W = E ≪≫ N) :
    A ≪≫ B ≪≫ M ≪≫ W ≪≫ T = A ≪≫ B ≪≫ E ≪≫ N ≪≫ T := by
  simpa only [Iso.trans_assoc] using
    congrArg (fun I : c ≅ e => A ≪≫ B ≪≫ I ≪≫ T) h

/-- Append the same complete Iso to the already-proved four-frame equality. -/
private theorem appendCompleteFourIsoEquality {C : Type uTransport} [Category.{vTransport} C]
    {a b c d e f : C} (A : a ≅ b) (B : b ≅ c) (E : c ≅ d) (K : d ≅ e)
    (N : e ≅ f) (J : a ≅ e) (h : A ≪≫ B ≪≫ E ≪≫ K = J) :
    A ≪≫ B ≪≫ E ≪≫ K ≪≫ N = J ≪≫ N := by
  simpa only [Iso.trans_assoc] using congrArg (fun I : a ≅ e => I ≪≫ N) h

/-- Carry an entire mapped Iso through both endpoint equalities and its actual mapped value. -/
private theorem mapIso_mpr_nativeValue
    {C : Type uTransport} [Category.{vTransport} C]
    {D : Type uMapped} [Category.{vMapped} D] (F : C ⥤ D)
    {x y x' y' : C} (hx : x = x') (hy : y = y')
    (I : x' ≅ y') {dx dy : D}
    (hfx : F.obj x' = dx) (hfy : F.obj y' = dy) (J : dx ≅ dy)
    (hMapped : F.mapIso I =
      Eq.mpr (congrArg₂ (fun r t : D => r ≅ t) hfx hfy) J) :
    F.mapIso (Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) I) =
      Eq.mpr (congrArg₂ (fun r t : D => r ≅ t)
        ((congrArg F.obj hx).trans hfx)
        ((congrArg F.obj hy).trans hfy)) J := by
  subst x
  subst y
  subst dx
  subst dy
  simpa only [type_mpr_sameValue] using hMapped

/-- The same complete mapped reflexive Iso has the value obtained from the actual object map. -/
private theorem mapIso_mpr_refl_nativeValue
    {C : Type uTransport} [Category.{vTransport} C]
    {D : Type uMapped} [Category.{vMapped} D] (F : C ⥤ D)
    {x y z : C} (hx : x = z) (hy : y = z)
    {value : D} (hz : F.obj z = value) :
    F.mapIso (Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) (Iso.refl z)) =
      Eq.mpr (congrArg₂ (fun r t : D => r ≅ t)
        ((congrArg F.obj hx).trans hz)
        ((congrArg F.obj hy).trans hz)) (Iso.refl value) := by
  subst x
  subst y
  subst value
  simpa only [type_mpr_sameValue] using Functor.mapIso_refl F z

/-- Prepending a proved equality bookend retains the complete transported Iso. -/
private theorem prependIsoEndpointTransport {C : Type uTransport} [Category.{vTransport} C]
    {x x' x'' y y' : C} (e : x = x') (hx : x' = x'') (hy : y = y') (I : x'' ≅ y') :
    eqToIso e ≪≫ Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) I =
      Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) (e.trans hx) hy) I := by
  cases e
  cases hx
  cases hy
  simp only [eqToIso_refl, Iso.refl_trans]

/-- Reindex the entire same Iso at its two actual native value equalities. -/
private theorem iso_mpr_nativeValue {C : Type uTransport} [Category.{vTransport} C]
    {x y x' y' dx dy : C} (hx : x = x') (hy : y = y') (I : x' ≅ y')
    (hfx : x' = dx) (hfy : y' = dy) (J : dx ≅ dy)
    (hNative : I = Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hfx hfy) J) :
    Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) I =
      Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) (hx.trans hfx) (hy.trans hfy)) J := by
  cases hx
  cases hy
  cases hfx
  cases hfy
  exact hNative

/-- A complete reflexive Iso has the same value after its actual common endpoint equality. -/
private theorem iso_mpr_refl_nativeValue {C : Type uTransport} [Category.{vTransport} C]
    {x y z value : C} (hx : x = z) (hy : y = z) (hz : z = value) :
    Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) (Iso.refl z) =
      Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) (hx.trans hz) (hy.trans hz)) (Iso.refl value) := by
  cases hx
  cases hy
  cases hz
  rfl

/-- A reflexive TYPE transport preserves its entire value, using only equality-proof irrelevance. -/
private theorem sameType_mpr {α : Sort uCast} (e : α = α) (x : α) : Eq.mpr e x = x := by
  have he : e = (rfl : α = α) := Subsingleton.elim _ _
  cases he
  rfl

/-- The opposite reflexive TYPE transport preserves the same entire value. -/
private theorem sameType_mp {α : Sort uCast} (e : α = α) (x : α) : Eq.mp e x = x := by
  have he : e = (rfl : α = α) := Subsingleton.elim _ _
  cases he
  rfl

universe uPathFrame uFrame vFrame uBFrame vBFrame wBFrame

-- Reindex an already-proved nonempty constructor comparison using genuine value equalities.
private theorem reindexNativeNonemptyComparison
    {P : Sort uPathFrame} {C : Type uFrame} [Category.{vFrame} C]
    (E V : P → C) (I : ∀ p : P, E p ≅ V p)
    {p p' : P} (hp : p = p') {z : C}
    (hE : E p' = z) (hV : V p' = z)
    (hI : I p' = eqToIso (hE.trans hV.symm)) :
    I p = eqToIso (((congrArg E hp).trans hE).trans
      ((congrArg V hp).trans hV).symm) := by
  cases hp
  simpa using hI

-- Keep both full replacement isomorphisms and expose the genuine nonempty frame.
private theorem frameNativePrescribedCompositor
    {B : Type uBFrame} [Bicategory.{wBFrame, vBFrame} B] {a b c : B}
    {z s s' : a ⟶ c} {x x' x'' : a ⟶ b} {y y' y'' : b ⟶ c}
    (Ia : z ≅ s) (M : z ≅ x ≫ y) (Ip : x ≅ x') (V : x' ≅ x'') (Iq : y ≅ y')
    (eC : s = s') (eG : y' = y'') :
    (Ia ≪≫ eqToIso eC).symm ≪≫ M ≪≫ whiskerRightIso (Ip ≪≫ V) y ≪≫
        whiskerLeftIso x'' (Iq ≪≫ eqToIso eG) =
      (eqToIso eC).symm ≪≫
        (Ia.symm ≪≫ M ≪≫ whiskerRightIso (Ip ≪≫ V) y ≪≫
          whiskerLeftIso x'' Iq) ≪≫ whiskerLeftIso x'' (eqToIso eG) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    whiskerLeftIso_hom, Bicategory.whiskerLeft_comp, Category.assoc]

-- The entire target whisker is the equality Iso of its actual composed value.
private theorem wholeWhiskerLeftEqToIso
    {B : Type uBFrame} [Bicategory.{wBFrame, vBFrame} B] {a b c : B}
    (x : a ⟶ b) {y y' : b ⟶ c} (eG : y = y') :
    whiskerLeftIso x (eqToIso eG) = eqToIso (congrArg (fun t => x ≫ t) eG) := by
  cases eG
  apply Iso.ext
  simp only [eqToIso_refl, whiskerLeftIso_hom, Iso.refl_hom, Bicategory.whiskerLeft_id]

-- Read back an actual whole-value representation; hJ must come from the literal RHS constructor.
private theorem frameNativeIso_of_fullHEq
    {C : Type uFrame} [Category.{vFrame} C] {s s' t t' : C}
    (eS : s = s') (eT : t = t') (I : s ≅ t) (J : s' ≅ t') (hJ : HEq J I) :
    (eqToIso eS).symm ≪≫ I ≪≫ eqToIso eT = J := by
  cases eS
  cases eT
  have hIJ : I = J := (eq_of_heq hJ).symm
  simpa only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl] using hIJ

/-- Cancel the full prefix frames using actual associator naturality before specializing their values. -/
private theorem unframeCompletePrefixStep
    {B : Type uBFrame} [Bicategory.{wBFrame, vBFrame} B] {a b c d : B}
    {i j : a ⟶ b} (g : b ⟶ c) (η : c ⟶ d) {x x' : a ⟶ d} {y y' : a ⟶ c}
    (E₁ : x ≅ x') (N₁ : x' ≅ j ≫ (g ≫ η))
    (E₂ : y ≅ y') (N₂ : y' ≅ j ≫ g) (S : i ≅ j) :
    E₁.symm ≪≫
        ((E₁ ≪≫ N₁ ≪≫ (whiskerRightIso S (g ≫ η)).symm) ≪≫
          (α_ i g η).symm ≪≫
            whiskerRightIso (E₂ ≪≫ N₂ ≪≫ (whiskerRightIso S g).symm).symm η) ≪≫
        whiskerRightIso E₂ η =
      N₁ ≪≫ (α_ j g η).symm ≪≫ whiskerRightIso N₂.symm η := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, inv_hom_whiskerRight, Category.comp_id]
  rw [associator_inv_naturality_left_assoc]
  simp only [inv_hom_whiskerRight_whiskerRight_assoc]

variable {B : Type uB} [hB : Bicategory.{wB, vB} B] (L : @Prefunctor Q hQ B hB.toQuiver)

/-- The genuine original free lift, with literal generating-object endpoints in its TYPE. -/
def liftValue {a b : Q} (f : (@FormalHom Q hQ) a b) :
    @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) :=
  @FreeBicategory.liftHom Q hQ B hB.toCategoryStruct L (formalObj a) (formalObj b) f

/-- The same native free lift on the full original quotient two-cell carrier. -/
def liftCell {a b : Q} {f g : (@FormalHom Q hQ) a b}
    (η : @Quiver.Hom ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b).toQuiver f g) :
    @Quiver.Hom (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
      (hB.homCategory (L.obj a) (L.obj b)).toQuiver
      (liftValue (Q := Q) L f) (liftValue (Q := Q) L g) :=
  (@FreeBicategory.lift Q hQ B hB L).map₂
    (a := formalObj a) (b := formalObj b) (f := f) (g := g) η

/-- The complete original native Iso image, with the same hom and inverse. -/
def liftIso {a b : Q} {f g : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g) :
    @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
      (hB.homCategory (L.obj a) (L.obj b))
      (liftValue (Q := Q) L f) (liftValue (Q := Q) L g) :=
  (@FreeBicategory.lift Q hQ B hB L).map₂Iso
    (a := formalObj a) (b := formalObj b) (f := f) (g := g) I

/-- The original lift maps the complete equality Iso with both actual directions. -/
theorem lift_eqToIso {a b : Q} {f g : (@FormalHom Q hQ) a b} (e : f = g) :
    liftIso (Q := Q) L (eqToIso e) =
      eqToIso (congrArg (liftValue (Q := Q) L) e) := by
  cases e
  apply Iso.ext
  rfl

/-- The same complete original native hom functor with its raw original endpoints. -/
def liftHomFunctor (a b : Q) :
    (@FormalHom Q hQ) a b ⥤ @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) :=
  (@FreeBicategory.lift Q hQ B hB L).mapFunctor (formalObj a) (formalObj b)

/-- Both native APIs map the same entire source Iso, with the same inverse and caps. -/
private theorem liftHomFunctor_mapIso {a b : Q} {f g : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g) :
    (liftHomFunctor (Q := Q) L a b).mapIso I = liftIso (Q := Q) L I := by
  apply Iso.ext
  rfl

/-- Use the original complete native hom dictionaries for both mapped endpoint transports. -/
private theorem liftIso_mpr_nativeValue {a b : Q}
    {x y x' y' : (@FormalHom Q hQ) a b} (hx : x = x') (hy : y = y')
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) x' y')
    {dx dy : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b)}
    (hfx : liftValue (Q := Q) L x' = dx) (hfy : liftValue (Q := Q) L y' = dy)
    (J : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
      (hB.homCategory (L.obj a) (L.obj b)) dx dy)
    (hMapped : liftIso (Q := Q) L I = Eq.mpr
      (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
        @Iso _ (hB.homCategory (L.obj a) (L.obj b)) r t) hfx hfy) J) :
    liftIso (Q := Q) L (Eq.mpr
      (congrArg₂ (fun r t : (@FormalHom Q hQ) a b =>
        @Iso _ (@formalCategory Q hQ a b) r t) hx hy) I) =
      Eq.mpr (congrArg₂
        (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj b)) r t)
        ((congrArg (liftValue (Q := Q) L) hx).trans hfx)
        ((congrArg (liftValue (Q := Q) L) hy).trans hfy)) J := by
  have hMap : (liftHomFunctor (Q := Q) L a b).mapIso I = Eq.mpr
      (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
        @Iso _ (hB.homCategory (L.obj a) (L.obj b)) r t) hfx hfy) J :=
    (liftHomFunctor_mapIso (Q := Q) L I).trans hMapped
  have h := @mapIso_mpr_nativeValue
    ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b)
    (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
    (hB.homCategory (L.obj a) (L.obj b)) (liftHomFunctor (Q := Q) L a b)
    x y x' y' hx hy I dx dy hfx hfy J hMap
  exact (liftHomFunctor_mapIso (Q := Q) L _).symm.trans h

/-- The original hom functor carries the complete reflexive Iso to its actual target value. -/
private theorem liftIso_mpr_refl_nativeValue {a b : Q}
    {x y z : (@FormalHom Q hQ) a b} (hx : x = z) (hy : y = z)
    {value : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b)}
    (hz : liftValue (Q := Q) L z = value) :
    liftIso (Q := Q) L (Eq.mpr
      (congrArg₂ (fun r t : (@FormalHom Q hQ) a b =>
        @Iso _ (@formalCategory Q hQ a b) r t) hx hy) (Iso.refl z)) =
      Eq.mpr (congrArg₂
        (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj b)) r t)
        ((congrArg (liftValue (Q := Q) L) hx).trans hz)
        ((congrArg (liftValue (Q := Q) L) hy).trans hz)) (Iso.refl value) := by
  have h := @mapIso_mpr_refl_nativeValue
    ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b)
    (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
    (hB.homCategory (L.obj a) (L.obj b)) (liftHomFunctor (Q := Q) L a b)
    x y z hx hy value hz
  exact (liftHomFunctor_mapIso (Q := Q) L _).symm.trans h

theorem liftValue_of {a b : Q} (f : @Quiver.Hom Q hQ a b) :
    liftValue (Q := Q) L (@FreeBicategory.Hom.of Q hQ a b f) = L.map f := rfl

theorem liftValue_id (a : Q) :
    liftValue (Q := Q) L (@FreeBicategory.Hom.id Q hQ a) =
      @CategoryStruct.id B hB.toCategoryStruct (L.obj a) := rfl

theorem liftValue_comp {a b c : Q} (f : (@FormalHom Q hQ) a b)
    (g : (@FormalHom Q hQ) b c) :
    liftValue (Q := Q) L (.comp f g) = liftValue (Q := Q) L f ≫ liftValue (Q := Q) L g := rfl

theorem liftIso_hom {a b : Q} {f g : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g) :
    (liftIso (Q := Q) L I).hom = liftCell (Q := Q) L I.hom := rfl

theorem liftIso_inv {a b : Q} {f g : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g) :
    (liftIso (Q := Q) L I).inv = liftCell (Q := Q) L I.inv := rfl

theorem liftIso_refl {a b : Q} (f : (@FormalHom Q hQ) a b) :
    liftIso (Q := Q) L (Iso.refl f) = Iso.refl (liftValue (Q := Q) L f) := by
  apply Iso.ext
  rfl

private theorem targetWhiskerRightIso_eqToIso {x y z : B} {r s : x ⟶ y}
    (e : r = s) (t : y ⟶ z) :
    whiskerRightIso (eqToIso e) t = eqToIso (congrArg (fun f => f ≫ t) e) := by
  cases e
  apply Iso.ext
  simp only [eqToIso_refl, whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight]

/-- The original right-whisker functor retains the complete identity Iso in its native hom Category. -/
private theorem whiskerRightIso_refl_native {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    whiskerRightIso (Iso.refl f) g = Iso.refl (f ≫ g) := by
  apply Iso.ext
  simp only [whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight]

/-- Right whiskering transports both actual endpoint equalities of the complete Iso. -/
private theorem whiskerRightIso_mpr_whole {a b c : B}
    {f f' g g' : a ⟶ b} (hf : f = f') (hg : g = g') (I : f' ≅ g') (h : b ⟶ c) :
    whiskerRightIso (Eq.mpr (congrArg₂ (fun r t : a ⟶ b => r ≅ t) hf hg) I) h =
      Eq.mpr (congrArg₂ (fun r t : a ⟶ c => r ≅ t)
        (congrArg (fun r => r ≫ h) hf) (congrArg (fun r => r ≫ h) hg))
        (whiskerRightIso I h) := by
  subst f'
  subst g'
  simp only [type_mpr_sameValue]

/-- The selected complete inverse associator is transported along the actual final arrow equality. -/
private theorem associator_symm_mpr_native {a b c d : B}
    (f : a ⟶ b) (g : b ⟶ c) {η θ : c ⟶ d} (e : η = θ) :
    (α_ f g η).symm = Eq.mpr
      (congrArg₂ (fun r t : a ⟶ d => r ≅ t)
        (congrArg (fun r => f ≫ (g ≫ r)) e)
        (congrArg (fun r => (f ≫ g) ≫ r) e)) (α_ f g θ).symm := by
  cases e
  rfl

/-- The complete one-generator structural word retains both actual prefix endpoint frames. -/
private theorem singletonPrefixBookendedWord {a b c : B}
    (i : a ⟶ a) (f : a ⟶ b) (η : b ⟶ c) {x : a ⟶ c} {y : a ⟶ b}
    (hi : i = 𝟙 a) (hx : x = f ≫ η) (hy : y = f) :
    (eqToIso hx ≪≫ (λ_ (f ≫ η)).symm ≪≫
      (eqToIso (congrArg (fun r : a ⟶ a => r ≫ (f ≫ η)) hi)).symm) ≪≫
        (α_ i f η).symm ≪≫
        whiskerRightIso (eqToIso hy ≪≫ (λ_ f).symm ≪≫
          (eqToIso (congrArg (fun r : a ⟶ a => r ≫ f) hi)).symm).symm η =
      eqToIso hx ≪≫ Iso.refl (f ≫ η) ≪≫
        (eqToIso (congrArg (fun r : a ⟶ b => r ≫ η) hy)).symm := by
  subst i
  subst x
  subst y
  simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, Iso.refl_hom]
  simp only [leftUnitor_whiskerRight, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The complete two-generator word retains its selected inverse associator and actual endpoint frames. -/
private theorem pairPrefixBookendedWord {a b c d : B}
    (i f : a ⟶ b) (g : b ⟶ c) (η : c ⟶ d) {x : a ⟶ d} {y : a ⟶ c}
    (hi : i = f) (hx : x = f ≫ (g ≫ η)) (hy : y = f ≫ g) :
    (eqToIso hx ≪≫ Iso.refl (f ≫ (g ≫ η)) ≪≫
      (eqToIso (congrArg (fun r : a ⟶ b => r ≫ (g ≫ η)) hi)).symm) ≪≫
        (α_ i g η).symm ≪≫
        whiskerRightIso (eqToIso hy ≪≫ Iso.refl (f ≫ g) ≪≫
          (eqToIso (congrArg (fun r : a ⟶ b => r ≫ g) hi)).symm).symm η =
      eqToIso hx ≪≫ (α_ f g η).symm ≪≫
        (eqToIso (congrArg (fun r : a ⟶ c => r ≫ η) hy)).symm := by
  subst i
  subst x
  subst y
  simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl]
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerRightIso_hom,
    id_whiskerRight, Category.comp_id]

/-- Standard prefix evaluation in the actual target hom bicategory. -/
def evaluateAux : ∀ {a b c : Q}, (@Quiver.Path Q hQ) a b →
    (@Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)) →
      (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
  | _, _, _, .nil, η => η
  | _, _, _, .cons p f, η =>
      evaluateAux p (@CategoryStruct.comp B hB.toCategoryStruct _ _ _ (L.map f) η)

/-- The empty original prefix leaves the given target cell unchanged. -/
theorem evaluateAux_nil {a b : Q}
    (η : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b)) :
    evaluateAux (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) η = η := by
  simp only [evaluateAux]

/-- The nonempty original prefix uses the same native target composition. -/
theorem evaluateAux_cons {a b c d : Q} (p : (@Quiver.Path Q hQ) a b)
    (f : @Quiver.Hom Q hQ b c) (η : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d)) :
    evaluateAux (Q := Q) L (p.cons f) η = evaluateAux (Q := Q) L p (L.map f ≫ η) := by
  simp only [evaluateAux]

/-- The normalized right-biased value, with an ordinary empty identity. -/
def evaluate : ∀ {a b : Q}, (@Quiver.Path Q hQ) a b → (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
  | a, _, .nil => @CategoryStruct.id B hB.toCategoryStruct (L.obj a)
  | _, _, .cons p f => evaluateAux (Q := Q) L p (L.map f)

/-- Ordinary-empty evaluation retains the actual native identity. -/
theorem evaluate_nil (a : Q) :
    evaluate (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) =
      @CategoryStruct.id B hB.toCategoryStruct (L.obj a) := by
  simp only [evaluate]

/-- Nonempty evaluation is precisely the original final generator prefixed by the original path. -/
theorem evaluate_cons {a b c : Q} (p : (@Quiver.Path Q hQ) a b) (f : @Quiver.Hom Q hQ b c) :
    evaluate (Q := Q) L (p.cons f) = evaluateAux (Q := Q) L p (L.map f) := by
  simp only [evaluate]

/-- A singleton evaluates to its original given target arrow. -/
theorem evaluate_toPath {a b : Q} (f : @Quiver.Hom Q hQ a b) :
    evaluate (Q := Q) L f.toPath = L.map f := by
  simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_nil]

/-- A generating pair evaluates to its original binary native composite. -/
theorem evaluate_pair {a b c : Q} (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) :
    evaluate (Q := Q) L (f.toPath.cons g) = L.map f ≫ L.map g := by
  simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_cons, evaluateAux_nil]

/-- Actual free evaluation reads back the standard prefix at all original arrows. -/
theorem lift_formalAux {a b c : Q} (p : (@Quiver.Path Q hQ) a b) (η : (@FormalHom Q hQ) b c) :
    liftValue (Q := Q) L (formalAux (Q := Q) p η) =
      evaluateAux (Q := Q) L p (liftValue (Q := Q) L η) := by
  induction p generalizing c with
  | nil => simp only [formalAux, evaluateAux]
  | cons p f ih =>
    simpa only [formalAux, evaluateAux, liftValue_comp, liftValue_of] using
      ih ((@FreeBicategory.Hom.comp Q hQ _ _ _) (.of f) η)

/-- The canonical source standard cell has its literal target standard value. -/
theorem lift_formalStandard {a b : Q} (p : (@Quiver.Path Q hQ) a b) :
    liftValue (Q := Q) L (formalStandard (Q := Q) p) = evaluate (Q := Q) L p := by
  cases p with
  | nil => simp only [formalStandard, evaluate, liftValue_id]
  | cons p f =>
    simpa only [formalStandard, evaluate, liftValue_of] using
      lift_formalAux (Q := Q) L p ((@FreeBicategory.Hom.of Q hQ _ _) f)

/-- The actual canonical evaluation uses the complete free source and its genuine lift. -/
def structuralEvaluation : @Pseudofunctor (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ) B hB :=
  (formalPseudofunctor (Q := Q)).comp ((@FreeBicategory.lift Q hQ B hB L))

/-- This is the fixed original object labeling. -/
theorem structuralEvaluation_obj (a : Q) :
    (structuralEvaluation (Q := Q) L).obj (locObj (Q := Q) a) = L.obj a := rfl

/-- The canonical one-cell action is the prescribed nonempty association. -/
theorem structuralEvaluation_map {a b : Q} (p : (@Quiver.Path Q hQ) a b) :
    (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) p) =
      evaluate (Q := Q) L p := by
  change liftValue (Q := Q) L (formalStandard (Q := Q) p) = evaluate (Q := Q) L p
  exact lift_formalStandard (Q := Q) L p

/-- The whole canonical compositor is the actual image of the chosen source free cap. -/
theorem structuralEvaluation_mapComp {a b c : Q} (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c) :
    (structuralEvaluation (Q := Q) L).mapComp (toLoc (Q := Q) p) (toLoc (Q := Q) q) =
      liftIso (Q := Q) L (formalConcatComparison (Q := Q) p q) := by
  change liftIso (Q := Q) L (formalConcatComparison (Q := Q) p q) ≪≫
    Iso.refl _ = _
  simp only [Iso.trans_refl]

/-- Its ordinary empty identity comparison is the actual free lift's identity comparison. -/
theorem structuralEvaluation_mapId (a : Q) :
    (structuralEvaluation (Q := Q) L).mapId (locObj (Q := Q) a) =
      Iso.refl (𝟙 (L.obj a)) := by
  change liftIso (Q := Q) L
      (Iso.refl ((@FreeBicategory.Hom.id Q hQ) a)) ≪≫
      Iso.refl (@CategoryStruct.id B hB.toCategoryStruct (L.obj a)) = _
  simp only [liftIso_refl, liftValue_id, Iso.refl_trans]

/-- The native right-biased evaluator with definitionally prescribed ordinary-empty values. -/
def normalizedPseudofunctor (L : @Prefunctor Q hQ B hB.toQuiver) :
    @Pseudofunctor (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ) B hB :=
  (structuralEvaluation (Q := Q) L).replaceMapViaIso
    (fun f => evaluate (Q := Q) L (underlyingPath (Q := Q) f))
    (fun {a b} f => by
      change @Iso
        (@Quiver.Hom B hB.toQuiver
          (L.obj (pathObject (Q := Q) a)) (L.obj (pathObject (Q := Q) b)))
        (hB.homCategory (L.obj (pathObject (Q := Q) a)) (L.obj (pathObject (Q := Q) b)))
        (liftValue (Q := Q) L (formalStandard (Q := Q) (underlyingPath (Q := Q) f)))
        (evaluate (Q := Q) L (underlyingPath (Q := Q) f))
      exact eqToIso (lift_formalStandard (Q := Q) L (underlyingPath (Q := Q) f)))

/-- The complete normalized evaluator retains the actual original object map. -/
theorem normalizedPseudofunctor_obj (a : Q) :
    (normalizedPseudofunctor (Q := Q) L).obj (locObj (Q := Q) a) = L.obj a := rfl

/-- Its arrow map is the actual normalized right-biased value. -/
theorem normalizedPseudofunctor_map {a b : Q} (p : (@Quiver.Path Q hQ) a b) :
    (normalizedPseudofunctor (Q := Q) L).map (toLoc (Q := Q) p) =
      evaluate (Q := Q) L p := rfl

/-- The ordinary-empty native identity cap remains the actual identity cap. -/
theorem normalizedPseudofunctor_mapId (a : Q) :
    (normalizedPseudofunctor (Q := Q) L).mapId
      (locObj (Q := Q) a) =
      Iso.refl (𝟙 (L.obj a)) := by
  change (Iso.refl (𝟙 (L.obj a))).symm ≪≫
    (structuralEvaluation (Q := Q) L).mapId (locObj (Q := Q) a) = _
  rw [structuralEvaluation_mapId]
  apply Iso.ext
  exact Category.id_comp _

/-- Standard target prefix evaluation commutes literally with the actual path concatenation. -/
theorem evaluateAux_comp {a b c d : Q} (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c)
    (η : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d)) :
    evaluateAux (Q := Q) L (p.comp q) η = evaluateAux (Q := Q) L p (evaluateAux (Q := Q) L q η) := by
  induction q generalizing d with
  | nil => simp only [Path.comp_nil, evaluateAux]
  | cons q f ih => simpa only [Path.comp_cons, evaluateAux] using ih (L.map f ≫ η)

/-- Actual concatenation evaluates to the same complete standard prefix at its native endpoints. -/
theorem evaluate_comp_cons {a b c d : Q}
    (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c)
    (f : @Quiver.Hom Q hQ c d) :
    evaluate (Q := Q) L (p.comp (q.cons f)) =
      evaluateAux (Q := Q) L p (evaluate (Q := Q) L (q.cons f)) := by
  simp only [Path.comp_cons, evaluate_cons, evaluateAux_comp]

/-- The native free-source evaluation retains the complete identity compositor of two generating arrows. -/
theorem structuralEvaluation_mapComp_singletons {a b c : Q} (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) :
    (structuralEvaluation (Q := Q) L).mapComp (toLoc (Q := Q) f.toPath) (toLoc (Q := Q) g.toPath) =
      (by
        have hConcatValue : evaluate (Q := Q) L ((f.toPath).comp (g.toPath)) = L.map f ≫ L.map g := by
          simp only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
            evaluate_cons, evaluateAux_cons, evaluateAux_nil]
        have hSource : (structuralEvaluation (Q := Q) L).map
            (toLoc (Q := Q) (f.toPath) ≫ toLoc (Q := Q) (g.toPath)) = L.map f ≫ L.map g :=
          (congrArg
            (fun r : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver
                (locObj (Q := Q) a) (locObj (Q := Q) c) => (structuralEvaluation (Q := Q) L).map r)
            (toLoc_comp (Q := Q) (f.toPath) (g.toPath))).trans
            ((structuralEvaluation_map (Q := Q) L ((f.toPath).comp (g.toPath))).trans hConcatValue)
        have hLeftValue : evaluate (Q := Q) L (f.toPath) = L.map f := by
          simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_nil]
        have hRightValue : evaluate (Q := Q) L (g.toPath) = L.map g := by
          simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_nil]
        have hTarget :
            (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) (f.toPath)) ≫
              (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) (g.toPath)) = L.map f ≫ L.map g :=
          congrArg₂
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
              fun r : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c) =>
                @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj b) (L.obj c) l r)
            ((structuralEvaluation_map (Q := Q) L (f.toPath)).trans hLeftValue)
            ((structuralEvaluation_map (Q := Q) L (g.toPath)).trans hRightValue)
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj c)) x y) hSource hTarget)
          (@Iso.refl (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
          (hB.homCategory (L.obj a) (L.obj c)) (L.map f ≫ L.map g))) := by
  let x : (@FormalHom Q hQ) a c := formalStandard (Q := Q) (f.toPath.comp g.toPath)
  let y : (@FormalHom Q hQ) a c :=
    .comp (formalStandard (Q := Q) f.toPath) (formalStandard (Q := Q) g.toPath)
  let z : (@FormalHom Q hQ) a c := .comp (.of f) (.of g)
  have hx : x = z := by
    simp only [x, z, Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
      formalStandard_cons, formalAux_cons, formalAux_nil]
  have hy : y = z := by
    simp only [y, z, formalStandard_toPath]
  have hz : liftValue (Q := Q) L z = L.map f ≫ L.map g := by
    simp only [z, liftValue_comp, liftValue_of]
  have hFormal : formalConcatComparison (Q := Q) f.toPath g.toPath =
      Eq.mpr (congrArg₂ (fun r t : (@FormalHom Q hQ) a c =>
        @Iso _ (@formalCategory Q hQ a c) r t) hx hy) (Iso.refl z) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hLift := congrArg
    (fun I : @Iso ((@FormalHom Q hQ) a c) (@formalCategory Q hQ a c) x y =>
      liftIso (Q := Q) L I) hFormal
  rw [structuralEvaluation_mapComp]
  exact hLift.trans (liftIso_mpr_refl_nativeValue (Q := Q) L hx hy hz)

/-- Prefixing a pair retains its identity compositor after genuine free evaluation. -/
theorem structuralEvaluation_mapComp_singleton_pair {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) (h : @Quiver.Hom Q hQ c d) :
    (structuralEvaluation (Q := Q) L).mapComp (toLoc (Q := Q) f.toPath) (toLoc (Q := Q) (g.toPath.cons h)) =
      (by
        have hConcatValue : evaluate (Q := Q) L ((f.toPath).comp (g.toPath.cons h)) =
          L.map f ≫ (L.map g ≫ L.map h) := by
          simp only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
            evaluate_cons, evaluateAux_cons, evaluateAux_nil]
        have hSource : (structuralEvaluation (Q := Q) L).map
            (toLoc (Q := Q) (f.toPath) ≫ toLoc (Q := Q) (g.toPath.cons h)) = L.map f ≫ (L.map g ≫ L.map h) :=
          (congrArg
            (fun r : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver
                (locObj (Q := Q) a) (locObj (Q := Q) d) => (structuralEvaluation (Q := Q) L).map r)
            (toLoc_comp (Q := Q) (f.toPath) (g.toPath.cons h))).trans
            ((structuralEvaluation_map (Q := Q) L ((f.toPath).comp (g.toPath.cons h))).trans hConcatValue)
        have hLeftValue : evaluate (Q := Q) L (f.toPath) = L.map f := by
          simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_nil]
        have hRightValue : evaluate (Q := Q) L (g.toPath.cons h) = L.map g ≫ L.map h := by
          simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_cons, evaluateAux_nil]
        have hTarget :
            (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) (f.toPath)) ≫
              (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) (g.toPath.cons h)) =
                L.map f ≫ (L.map g ≫ L.map h) :=
          congrArg₂
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
              fun r : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj d) =>
                @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj b) (L.obj d) l r)
            ((structuralEvaluation_map (Q := Q) L (f.toPath)).trans hLeftValue)
            ((structuralEvaluation_map (Q := Q) L (g.toPath.cons h)).trans hRightValue)
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj d)) x y) hSource hTarget)
          (@Iso.refl (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
          (hB.homCategory (L.obj a) (L.obj d)) (L.map f ≫ (L.map g ≫ L.map h)))) := by
  let x : (@FormalHom Q hQ) a d := formalStandard (Q := Q) (f.toPath.comp (g.toPath.cons h))
  let y : (@FormalHom Q hQ) a d :=
    .comp (formalStandard (Q := Q) f.toPath) (formalStandard (Q := Q) (g.toPath.cons h))
  let z : (@FormalHom Q hQ) a d := .comp (.of f) (.comp (.of g) (.of h))
  have hx : x = z := by
    simp only [x, z, Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
      formalStandard_cons, formalAux_cons, formalAux_nil]
  have hy : y = z := by
    simp only [y, z, formalStandard_toPath, formalStandard_pair]
  have hz : liftValue (Q := Q) L z = L.map f ≫ (L.map g ≫ L.map h) := by
    simp only [z, liftValue_comp, liftValue_of]
  have hFormal : formalConcatComparison (Q := Q) f.toPath (g.toPath.cons h) =
      Eq.mpr (congrArg₂ (fun r t : (@FormalHom Q hQ) a d =>
        @Iso _ (@formalCategory Q hQ a d) r t) hx hy) (Iso.refl z) := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hLift := congrArg
    (fun I : @Iso ((@FormalHom Q hQ) a d) (@formalCategory Q hQ a d) x y =>
      liftIso (Q := Q) L I) hFormal
  rw [structuralEvaluation_mapComp]
  exact hLift.trans (liftIso_mpr_refl_nativeValue (Q := Q) L hx hy hz)

/-- Reassociating three actual generators retains the original target hom inverse associator. -/
theorem structuralEvaluation_mapComp_pair_singleton {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) (h : @Quiver.Hom Q hQ c d) :
    (structuralEvaluation (Q := Q) L).mapComp (toLoc (Q := Q) (f.toPath.cons g)) (toLoc (Q := Q) h.toPath) =
      (by
        have hConcatValue : evaluate (Q := Q) L ((f.toPath.cons g).comp (h.toPath)) =
          L.map f ≫ (L.map g ≫ L.map h) := by
          simp only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
            evaluate_cons, evaluateAux_cons, evaluateAux_nil]
        have hSource : (structuralEvaluation (Q := Q) L).map
            (toLoc (Q := Q) (f.toPath.cons g) ≫ toLoc (Q := Q) (h.toPath)) = L.map f ≫ (L.map g ≫ L.map h) :=
          (congrArg
            (fun r : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver
                (locObj (Q := Q) a) (locObj (Q := Q) d) => (structuralEvaluation (Q := Q) L).map r)
            (toLoc_comp (Q := Q) (f.toPath.cons g) (h.toPath))).trans
            ((structuralEvaluation_map (Q := Q) L ((f.toPath.cons g).comp (h.toPath))).trans hConcatValue)
        have hLeftValue : evaluate (Q := Q) L (f.toPath.cons g) = L.map f ≫ L.map g := by
          simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_cons, evaluateAux_nil]
        have hRightValue : evaluate (Q := Q) L (h.toPath) = L.map h := by
          simp only [Quiver.Hom.toPath, evaluate_cons, evaluateAux_nil]
        have hTarget :
            (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) (f.toPath.cons g)) ≫
              (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) (h.toPath)) = (L.map f ≫ L.map g) ≫ L.map h :=
          congrArg₂
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
              fun r : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d) =>
                @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj c) (L.obj d) l r)
            ((structuralEvaluation_map (Q := Q) L (f.toPath.cons g)).trans hLeftValue)
            ((structuralEvaluation_map (Q := Q) L (h.toPath)).trans hRightValue)
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj d)) x y) hSource hTarget)
          ((@Bicategory.associator B hB (L.obj a) (L.obj b) (L.obj c) (L.obj d)
          (L.map f) (L.map g) (L.map h)).symm)) := by
  let x : (@FormalHom Q hQ) a d := formalStandard (Q := Q) ((f.toPath.cons g).comp h.toPath)
  let y : (@FormalHom Q hQ) a d :=
    .comp (formalStandard (Q := Q) (f.toPath.cons g)) (formalStandard (Q := Q) h.toPath)
  let x' : (@FormalHom Q hQ) a d := .comp (.of f) (.comp (.of g) (.of h))
  let y' : (@FormalHom Q hQ) a d := .comp (.comp (.of f) (.of g)) (.of h)
  let I : @Iso ((@FormalHom Q hQ) a d) (@formalCategory Q hQ a d) x' y' :=
    (formalAssociator (Q := Q) (.of f) (.of g) (.of h)).symm
  let J : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (L.map f ≫ (L.map g ≫ L.map h)) ((L.map f ≫ L.map g) ≫ L.map h) :=
    (α_ (L.map f) (L.map g) (L.map h)).symm
  have hx : x = x' := by
    simp only [x, x', Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
      formalStandard_cons, formalAux_cons, formalAux_nil]
  have hy : y = y' := by
    simp only [y, y', formalStandard_pair, formalStandard_toPath]
  have hfx : liftValue (Q := Q) L x' = L.map f ≫ (L.map g ≫ L.map h) := by
    simp only [x', liftValue_comp, liftValue_of]
  have hfy : liftValue (Q := Q) L y' = (L.map f ≫ L.map g) ≫ L.map h := by
    simp only [y', liftValue_comp, liftValue_of]
  have hMapped : liftIso (Q := Q) L I = Eq.mpr
      (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
        @Iso _ (hB.homCategory (L.obj a) (L.obj d)) r t) hfx hfy) J := by
    apply Iso.ext
    rfl
  have hFormal : formalConcatComparison (Q := Q) (f.toPath.cons g) h.toPath =
      Eq.mpr (congrArg₂ (fun r t : (@FormalHom Q hQ) a d =>
        @Iso _ (@formalCategory Q hQ a d) r t) hx hy) I := by
    apply Iso.ext
    exact Subsingleton.elim _ _
  have hLift := congrArg
    (fun K : @Iso ((@FormalHom Q hQ) a d) (@formalCategory Q hQ a d) x y =>
      liftIso (Q := Q) L K) hFormal
  rw [structuralEvaluation_mapComp]
  exact hLift.trans (liftIso_mpr_nativeValue (Q := Q) L hx hy I hfx hfy J hMapped)

/-- The actual standard prefix comparison with the ordinary empty value. -/
def normalizedPrefixComparison : ∀ {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    (η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)), evaluateAux (Q := Q) L p η ≅ evaluate (Q := Q) L p ≫ η
  | a, _, c, .nil, η => by
      have hSource := evaluateAux_nil (Q := Q) L η
      have hTarget := congrArg (fun r => r ≫ η) (evaluate_nil (Q := Q) L a)
      exact Eq.mpr
        (congrArg₂ (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) x y) hSource hTarget)
        ((@Bicategory.leftUnitor B hB _ _) η).symm
  | a, _, c, .cons p f, η => by
      have hSource := evaluateAux_cons (Q := Q) L p f η
      have hTarget := congrArg (fun r => r ≫ η) (evaluate_cons (Q := Q) L p f)
      exact Eq.mpr
        (congrArg₂ (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) x y) hSource hTarget)
        (normalizedPrefixComparison p (L.map f ≫ η) ≪≫
          ((@Bicategory.associator B hB _ _ _ _)
            (evaluate (Q := Q) L p) (L.map f) η).symm ≪≫
          (@whiskerRightIso B hB _ _ _ _ _)
            (normalizedPrefixComparison p (L.map f)).symm η)

/-- The actual complete target singleton prefix value, at the same original generating arrow. -/
private theorem evaluateAux_singleton_native {a b c : Q} (f : @Quiver.Hom Q hQ a b)
    (η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)) :
    evaluateAux (Q := Q) L f.toPath η = L.map f ≫ η := by
  simp only [Quiver.Hom.toPath, evaluateAux_cons, evaluateAux_nil]

/-- The complete target pair prefix value has exactly its two original generating factors. -/
private theorem evaluateAux_pair_native {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c)
    (η : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d)) :
    evaluateAux (Q := Q) L (f.toPath.cons g) η = L.map f ≫ (L.map g ≫ η) := by
  simp only [Quiver.Hom.toPath, evaluateAux_cons, evaluateAux_nil]

/-- Read the original normalized empty prefix at its literal complete native unitor Type. -/
private theorem normalizedPrefixComparison_nil_native {a b : Q}
    (η : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b)) :
    normalizedPrefixComparison (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) η =
      eqToIso (evaluateAux_nil (Q := Q) L η) ≪≫
        ((@Bicategory.leftUnitor B hB _ _) η).symm ≪≫
        (eqToIso (congrArg (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a) => r ≫ η)
          (evaluate_nil (Q := Q) L a))).symm := by
  have h : HEq
      (normalizedPrefixComparison (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) η)
      (((@Bicategory.leftUnitor B hB _ _) η).symm) := by
    conv_lhs => unfold normalizedPrefixComparison
    exact heq_mpr_wholeValue _ _
  exact (iso_mpr_of_wholeHEq
    (evaluateAux_nil (Q := Q) L η)
    (congrArg (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a) => r ≫ η)
      (evaluate_nil (Q := Q) L a))
    _ _ h).trans (iso_mpr_actual_bookends _ _ _)

/-- Hold the complete original cons return Type and its two proved evaluation bookends together. -/
private theorem normalizedPrefixComparison_cons_readback {a b c d : Q}
    (p : (@Quiver.Path Q hQ) a b) (f : @Quiver.Hom Q hQ b c)
    (η : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d)) :
    normalizedPrefixComparison (Q := Q) L (p.cons f) η =
      eqToIso (evaluateAux_cons (Q := Q) L p f η) ≪≫
        (normalizedPrefixComparison (Q := Q) L p (L.map f ≫ η) ≪≫
          (α_ (evaluate (Q := Q) L p) (L.map f) η).symm ≪≫
          whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm η) ≪≫
        (eqToIso (congrArg
          (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) => r ≫ η)
          (evaluate_cons (Q := Q) L p f))).symm := by
  let I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (evaluateAux (Q := Q) L p (L.map f ≫ η)) (evaluateAux (Q := Q) L p (L.map f) ≫ η) :=
    normalizedPrefixComparison (Q := Q) L p (L.map f ≫ η) ≪≫
      (α_ (evaluate (Q := Q) L p) (L.map f) η).symm ≪≫
      whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm η
  have h : HEq (normalizedPrefixComparison (Q := Q) L (p.cons f) η) I := by
    conv_lhs => unfold normalizedPrefixComparison
    exact heq_mpr_wholeValue _ _
  exact (iso_mpr_of_wholeHEq
    (evaluateAux_cons (Q := Q) L p f η)
    (congrArg (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) => r ≫ η)
      (evaluate_cons (Q := Q) L p f))
    _ I h).trans (iso_mpr_actual_bookends _ _ I)

/-- At one original generator the complete normalized prefix word is the native identity Iso. -/
private theorem normalizedPrefixComparison_singleton_native {a b c : Q}
    (f : @Quiver.Hom Q hQ a b)
    (η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)) :
    normalizedPrefixComparison (Q := Q) L f.toPath η =
      eqToIso (evaluateAux_singleton_native (Q := Q) L f η) ≪≫
        Iso.refl (L.map f ≫ η) ≪≫
        (eqToIso (congrArg
          (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) => r ≫ η)
          (evaluate_toPath (Q := Q) L f))).symm := by
  let p : (@Quiver.Path Q hQ) a a := Path.nil
  have hRaw :
      normalizedPrefixComparison (Q := Q) L p (L.map f ≫ η) ≪≫
        (α_ (evaluate (Q := Q) L p) (L.map f) η).symm ≪≫
        whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm η =
      eqToIso (evaluateAux_nil (Q := Q) L (L.map f ≫ η)) ≪≫ Iso.refl (L.map f ≫ η) ≪≫
        (eqToIso (congrArg
          (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) => r ≫ η)
          (evaluateAux_nil (Q := Q) L (L.map f)))).symm := by
    rw [normalizedPrefixComparison_nil_native, normalizedPrefixComparison_nil_native]
    exact singletonPrefixBookendedWord (evaluate (Q := Q) L p) (L.map f) η
      (evaluate_nil (Q := Q) L a)
      (evaluateAux_nil (Q := Q) L (L.map f ≫ η))
      (evaluateAux_nil (Q := Q) L (L.map f))
  have hCast := congrArg
    (fun I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
      (hB.homCategory (L.obj a) (L.obj c))
      (evaluateAux (Q := Q) L p (L.map f ≫ η)) (evaluateAux (Q := Q) L p (L.map f) ≫ η) =>
      eqToIso (evaluateAux_cons (Q := Q) L p f η) ≪≫ I ≪≫
        (eqToIso (congrArg
          (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) => r ≫ η)
          (evaluate_cons (Q := Q) L p f))).symm) hRaw
  have h := (normalizedPrefixComparison_cons_readback (Q := Q) L p f η).trans hCast
  have hCombined := composeCompleteIsoBooks
    (evaluateAux_cons (Q := Q) L p f η)
    (congrArg (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) => r ≫ η)
      (evaluate_cons (Q := Q) L p f))
    (evaluateAux_nil (Q := Q) L (L.map f ≫ η))
    (congrArg (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) => r ≫ η)
      (evaluateAux_nil (Q := Q) L (L.map f)))
    (Iso.refl (L.map f ≫ η))
  simpa only [p, Quiver.Hom.toPath] using h.trans hCombined

/-- At two original generators the normalized word retains the selected entire inverse associator. -/
private theorem normalizedPrefixComparison_pair_native {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c)
    (η : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d)) :
    normalizedPrefixComparison (Q := Q) L (f.toPath.cons g) η =
      eqToIso (evaluateAux_pair_native (Q := Q) L f g η) ≪≫
        (α_ (L.map f) (L.map g) η).symm ≪≫
        (eqToIso (congrArg
          (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) => r ≫ η)
          (evaluate_pair (Q := Q) L f g))).symm := by
  have hRaw :
      normalizedPrefixComparison (Q := Q) L f.toPath (L.map g ≫ η) ≪≫
        (α_ (evaluate (Q := Q) L f.toPath) (L.map g) η).symm ≪≫
        whiskerRightIso (normalizedPrefixComparison (Q := Q) L f.toPath (L.map g)).symm η =
      eqToIso (evaluateAux_singleton_native (Q := Q) L f (L.map g ≫ η)) ≪≫
        (α_ (L.map f) (L.map g) η).symm ≪≫
        (eqToIso (congrArg
          (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) => r ≫ η)
          (evaluateAux_singleton_native (Q := Q) L f (L.map g)))).symm := by
    rw [normalizedPrefixComparison_singleton_native, normalizedPrefixComparison_singleton_native]
    exact pairPrefixBookendedWord (evaluate (Q := Q) L f.toPath) (L.map f) (L.map g) η
      (evaluate_toPath (Q := Q) L f)
      (evaluateAux_singleton_native (Q := Q) L f (L.map g ≫ η))
      (evaluateAux_singleton_native (Q := Q) L f (L.map g))
  have hCast := congrArg
    (fun I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (evaluateAux (Q := Q) L f.toPath (L.map g ≫ η))
      (evaluateAux (Q := Q) L f.toPath (L.map g) ≫ η) =>
      eqToIso (evaluateAux_cons (Q := Q) L f.toPath g η) ≪≫ I ≪≫
        (eqToIso (congrArg
          (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) => r ≫ η)
          (evaluate_cons (Q := Q) L f.toPath g))).symm) hRaw
  have h := (normalizedPrefixComparison_cons_readback (Q := Q) L f.toPath g η).trans hCast
  have hCombined := composeCompleteIsoBooks
    (evaluateAux_cons (Q := Q) L f.toPath g η)
    (congrArg (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) => r ≫ η)
      (evaluate_cons (Q := Q) L f.toPath g))
    (evaluateAux_singleton_native (Q := Q) L f (L.map g ≫ η))
    (congrArg (fun r : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) => r ≫ η)
      (evaluateAux_singleton_native (Q := Q) L f (L.map g)))
    (α_ (L.map f) (L.map g) η).symm
  exact h.trans hCombined

/-- A genuine free lift preserves an actual right-whiskered Iso with its full prescribed hom and inverse. -/
theorem lift_whiskerRightIso {a b c : Q} {f g : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g)
    (h : (@FormalHom Q hQ) b c) :
    liftIso (Q := Q) L (formalWhiskerRightIso (Q := Q) I h) =
      whiskerRightIso (liftIso (Q := Q) L I)
        (liftValue (Q := Q) L h) := by
  apply Iso.ext
  change liftCell (Q := Q) L
      (formalWhiskerRight (Q := Q) I.hom h) =
    liftCell (Q := Q) L I.hom ▷ liftValue (Q := Q) L h
  exact @Quot.inductionOn
    (@FreeBicategory.Hom₂ Q hQ (formalObj (Q := Q) a) (formalObj (Q := Q) b) f g)
    (@FreeBicategory.Rel Q hQ (formalObj (Q := Q) a) (formalObj (Q := Q) b) f g)
    (fun η =>
      liftCell (Q := Q) L
          (formalWhiskerRight (Q := Q) η h) =
        liftCell (Q := Q) L η ▷
          liftValue (Q := Q) L h)
    I.hom (fun η => rfl)

/-- The selected free associator is mapped to the complete actual target hom associator. -/
theorem lift_associatorIso {a b c d : Q} (f : (@FormalHom Q hQ) a b)
    (g : (@FormalHom Q hQ) b c) (h : (@FormalHom Q hQ) c d) :
    liftIso (Q := Q) L
      (formalAssociator (Q := Q) f g h) =
      α_ (liftValue (Q := Q) L f) (liftValue (Q := Q) L g)
        (liftValue (Q := Q) L h) := by
  apply Iso.ext
  rfl

/-- The full original free left unitor has the same actual target unitor image. -/
theorem lift_leftUnitorIso {a b : Q} (f : (@FormalHom Q hQ) a b) :
    liftIso (Q := Q) L (formalLeftUnitor (Q := Q) f) = λ_ (liftValue (Q := Q) L f) := by
  apply Iso.ext
  rfl

/-- Composition of the full actual free caps is retained by the original hom functor. -/
theorem lift_transIso {a b : Q} {f g h : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g)
    (J : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) g h) :
    liftIso (Q := Q) L (I ≪≫ J) =
      liftIso (Q := Q) L I ≪≫ liftIso (Q := Q) L J :=
  @Functor.mapIso_trans ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b)
    (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b)) (hB.homCategory (L.obj a) (L.obj b))
    (liftHomFunctor (Q := Q) L a b) f g h I J

/-- The same hom functor retains the inverse direction of each selected actual cap. -/
theorem lift_symmIso {a b : Q} {f g : (@FormalHom Q hQ) a b}
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) f g) :
    liftIso (Q := Q) L I.symm = (liftIso (Q := Q) L I).symm :=
  @Functor.mapIso_symm ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b)
    (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b)) (hB.homCategory (L.obj a) (L.obj b))
    (liftHomFunctor (Q := Q) L a b) f g I

/-- Reindexing a source free cap at a proved one-cell equality retains its actual image and equality bookend. -/
theorem lift_sourceCastIso {a b : Q} {f g h : (@FormalHom Q hQ) a b} (e : f = g)
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) g h) :
    liftIso (Q := Q) L (e.symm ▸ I) =
      eqToIso (congrArg (liftValue (Q := Q) L) e) ≪≫ liftIso (Q := Q) L I := by
  cases e
  simpa only [eqToIso_refl] using
    (Iso.refl_trans (liftIso (Q := Q) L I)).symm

/-- The full target image of the chosen free prefix cap, reindexed only by proved value equalities. -/
def imagePrefixComparison {a b c : Q} (p : (@Quiver.Path Q hQ) a b) (η : (@FormalHom Q hQ) b c) :
    evaluateAux (Q := Q) L p (liftValue (Q := Q) L η) ≅
      evaluate (Q := Q) L p ≫ liftValue (Q := Q) L η :=
  (eqToIso (lift_formalAux (Q := Q) L p η)).symm ≪≫
    liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p η) ≪≫
      eqToIso ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) p) η).trans
        (congrArg (fun f => f ≫ liftValue (Q := Q) L η)
          (lift_formalStandard (Q := Q) L p)))

/-- The same full prefix image has its actual right-whiskered equality bookend. -/
theorem imagePrefixComparison_eq_whisker {a b c : Q}
    (p : (@Quiver.Path Q hQ) a b) (η : (@FormalHom Q hQ) b c) :
    imagePrefixComparison (Q := Q) L p η =
      (eqToIso (lift_formalAux (Q := Q) L p η)).symm ≪≫
        liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p η) ≪≫
        whiskerRightIso (eqToIso (lift_formalStandard (Q := Q) L p))
          (liftValue (Q := Q) L η) := by
  have hLast :
      eqToIso ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) p) η).trans
        (congrArg (fun f => f ≫ liftValue (Q := Q) L η)
          (lift_formalStandard (Q := Q) L p))) =
      whiskerRightIso (eqToIso (lift_formalStandard (Q := Q) L p))
        (liftValue (Q := Q) L η) := by
    simpa only [liftValue_comp] using
      (targetWhiskerRightIso_eqToIso
        (lift_formalStandard (Q := Q) L p) (liftValue (Q := Q) L η)).symm
  exact congrArg
    (fun I : liftValue (Q := Q) L
        ((@FreeBicategory.Hom.comp Q hQ _ _ _) (formalStandard (Q := Q) p) η) ≅
        evaluate (Q := Q) L p ≫ liftValue (Q := Q) L η =>
      (eqToIso (lift_formalAux (Q := Q) L p η)).symm ≪≫
        liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p η) ≪≫ I) hLast

universe uI vI uJ vJ

/-- Cancel both bookends in the complete Iso before specializing the native evaluation values. -/
private theorem cancelCompleteIsoBookends {C : Type uI} [Category.{vI} C]
    {a b c d : C} (E : a ≅ b) (M : a ≅ c) (W : c ≅ d) :
    E ≪≫ (E.symm ≪≫ M ≪≫ W) ≪≫ W.symm = M := by
  simp only [Iso.trans_assoc, Iso.self_symm_id_assoc, Iso.self_symm_id, Iso.trans_refl]

/-- The entire four-equality Iso chain is the same internally proved endpoint transport. -/
private theorem completeEqualityIsoChain {C : Type uI} [Category.{vI} C]
    {a b c d e : C} (i : a = b) (h : a = c) (j : c = d) (k : d = e) (q : b = e) :
    (eqToIso i).symm ≪≫ eqToIso h ≪≫ eqToIso j ≪≫ eqToIso k = eqToIso q := by
  cases i
  cases h
  cases j
  cases k
  simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans]

/-- Transport of both endpoints commutes with composition of the complete original Isos. -/
private theorem transportBothEndpoints_comp {C : Type uI} [Category.{vI} C]
    {x x' y y' z z' : C} (hx : x = x') (hy : y = y') (hz : z = z')
    (I : x' ≅ y') (J : y' ≅ z') :
    Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hz) (I ≪≫ J) =
      Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) I ≪≫
        Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hy hz) J := by
  cases hx
  cases hy
  cases hz
  rfl

/-- Reindex a complete mapped Iso through the actual value equalities on both sides. -/
private theorem reindexMappedComparison
    {C : Type uI} [Category.{vI} C] {D : Type uJ} [Category.{vJ} D] (F : C ⥤ D)
    {x x' y y' : C} {u u' v v' : D}
    (hx : x = x') (hy : y = y') (eS : F.obj x = u) (eT : F.obj y = v)
    (rS : F.obj x' = u') (rT : F.obj y' = v') (hu : u = u') (hv : v = v')
    (I : x' ≅ y') (J : u' ≅ v')
    (hRaw : (eqToIso rS).symm ≪≫ F.mapIso I ≪≫ eqToIso rT = J) :
    (eqToIso eS).symm ≪≫
        F.mapIso (Eq.mpr (congrArg₂ (fun r t : C => r ≅ t) hx hy) I) ≪≫ eqToIso eT =
      Eq.mpr (congrArg₂ (fun r t : D => r ≅ t) hu hv) J := by
  cases hx
  cases hy
  cases eS
  cases eT
  cases rS
  cases rT
  cases hu
  cases hv
  simpa only [sameType_mpr, sameType_mp, eqToIso_refl, Iso.refl_symm,
    Iso.refl_trans, Iso.trans_refl] using hRaw

/-- Hold the complete native source and target hom Types before the recursive prefix is specialized. -/
private theorem reindexLiftedComparison {a b : Q}
    {x x' y y' : (@FormalHom Q hQ) a b}
    {u u' v v' : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b)}
    (hx : x = x') (hy : y = y')
    (eS : liftValue (Q := Q) L x = u) (eT : liftValue (Q := Q) L y = v)
    (rS : liftValue (Q := Q) L x' = u') (rT : liftValue (Q := Q) L y' = v')
    (hu : u = u') (hv : v = v')
    (I : @Iso ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b) x' y')
    (J : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
      (hB.homCategory (L.obj a) (L.obj b)) u' v')
    (hRaw : (eqToIso rS).symm ≪≫ liftIso (Q := Q) L I ≪≫ eqToIso rT = J) :
    (eqToIso eS).symm ≪≫ liftIso (Q := Q) L (Eq.mpr
      (congrArg₂ (fun r t : (@FormalHom Q hQ) a b =>
        @Iso _ (@formalCategory Q hQ a b) r t) hx hy) I) ≪≫ eqToIso eT =
      Eq.mpr (congrArg₂
        (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj b)) r t) hu hv) J := by
  have hRawF : (eqToIso rS).symm ≪≫ (liftHomFunctor (Q := Q) L a b).mapIso I ≪≫
      eqToIso rT = J :=
    (congrArg (fun K : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
      (hB.homCategory (L.obj a) (L.obj b)) (liftValue (Q := Q) L x') (liftValue (Q := Q) L y') =>
        (eqToIso rS).symm ≪≫ K ≪≫ eqToIso rT)
      (liftHomFunctor_mapIso (Q := Q) L I)).trans hRaw
  have h := @reindexMappedComparison
    ((@FormalHom Q hQ) a b) (@formalCategory Q hQ a b)
    (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
    (hB.homCategory (L.obj a) (L.obj b)) (liftHomFunctor (Q := Q) L a b)
    x x' y y' u u' v v' hx hy eS eT rS rT hu hv I J hRawF
  have hBridge := congrArg
    (fun K : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
      (hB.homCategory (L.obj a) (L.obj b)) (liftValue (Q := Q) L x) (liftValue (Q := Q) L y) =>
      (eqToIso eS).symm ≪≫ K ≪≫ eqToIso eT)
    (liftHomFunctor_mapIso (Q := Q) L
      (Eq.mpr (congrArg₂ (fun r t : (@FormalHom Q hQ) a b =>
        @Iso _ (@formalCategory Q hQ a b) r t) hx hy) I)).symm
  exact hBridge.trans h

/-- The full unframed prefix step follows from the actual smaller-path induction result. -/
private theorem unframedImagePrefixStep {a b₀ b₁ c : Q} (p : (@Quiver.Path Q hQ) a b₀)
    (f : @Quiver.Hom Q hQ b₀ b₁) (η : (@FormalHom Q hQ) b₁ c)
    (ih : ∀ {d : Q} (θ : (@FormalHom Q hQ) b₀ d),
      imagePrefixComparison (Q := Q) L p θ =
        normalizedPrefixComparison (Q := Q) L p (liftValue (Q := Q) L θ)) :
    (eqToIso (lift_formalAux (Q := Q) L p (.comp (.of f) η))).symm ≪≫
        liftIso (Q := Q) L
          (formalPrefixComparison (Q := Q) p (.comp (.of f) η) ≪≫
            (formalAssociator (Q := Q) (formalStandard (Q := Q) p) (.of f) η).symm ≪≫
            formalWhiskerRightIso (Q := Q) (formalPrefixComparison (Q := Q) p (.of f)).symm η) ≪≫
        eqToIso ((liftValue_comp (Q := Q) L (formalAux (Q := Q) p (.of f)) η).trans
          (congrArg (fun r => r ≫ liftValue (Q := Q) L η) (lift_formalAux (Q := Q) L p (.of f)))) =
      normalizedPrefixComparison (Q := Q) L p (L.map f ≫ liftValue (Q := Q) L η) ≪≫
        (α_ (evaluate (Q := Q) L p) (L.map f) (liftValue (Q := Q) L η)).symm ≪≫
        whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm
          (liftValue (Q := Q) L η) := by
  have hAux {d : Q} (θ : (@FormalHom Q hQ) b₀ d) :
      liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p θ) =
        eqToIso (lift_formalAux (Q := Q) L p θ) ≪≫
          normalizedPrefixComparison (Q := Q) L p (liftValue (Q := Q) L θ) ≪≫
          (whiskerRightIso (eqToIso (lift_formalStandard (Q := Q) L p))
            (liftValue (Q := Q) L θ)).symm := by
    let Eθ := eqToIso (lift_formalAux (Q := Q) L p θ)
    let Wθ := whiskerRightIso (eqToIso (lift_formalStandard (Q := Q) L p))
      (liftValue (Q := Q) L θ)
    have hp : Eθ.symm ≪≫
        liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p θ) ≪≫
        Wθ = normalizedPrefixComparison (Q := Q) L p (liftValue (Q := Q) L θ) := by
      simpa only [Eθ, Wθ] using
        (imagePrefixComparison_eq_whisker (Q := Q) L p θ).symm.trans (ih θ)
    have hCancel :
        Eθ ≪≫ (Eθ.symm ≪≫
          liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p θ) ≪≫ Wθ) ≪≫
            Wθ.symm = liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p θ) := by
      exact cancelCompleteIsoBookends Eθ
        (liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p θ)) Wθ
    exact hCancel.symm.trans (congrArg
      (fun I : evaluateAux (Q := Q) L p (liftValue (Q := Q) L θ) ≅
          evaluate (Q := Q) L p ≫ liftValue (Q := Q) L θ =>
        Eθ ≪≫ I ≪≫ Wθ.symm) hp)
  let f₀ : (@FormalHom Q hQ) b₀ b₁ := @FreeBicategory.Hom.of Q hQ b₀ b₁ f
  let u := liftValue (Q := Q) L η
  let E₁ := eqToIso (lift_formalAux (Q := Q) L p (.comp f₀ η))
  let E₂ := eqToIso (lift_formalAux (Q := Q) L p f₀)
  let S := eqToIso (lift_formalStandard (Q := Q) L p)
  have hLast :
      eqToIso ((liftValue_comp (Q := Q) L (formalAux (Q := Q) p (.of f)) η).trans
        (congrArg (fun r => r ≫ u) (lift_formalAux (Q := Q) L p (.of f)))) =
        whiskerRightIso E₂ u := by
    simpa only [liftValue_comp, E₂, f₀] using
      (targetWhiskerRightIso_eqToIso (lift_formalAux (Q := Q) L p (.of f)) u).symm
  rw [hLast]
  simp only [lift_transIso, lift_symmIso, lift_associatorIso, lift_whiskerRightIso]
  rw [hAux, hAux]
  exact unframeCompletePrefixStep (liftValue (Q := Q) L f₀) u E₁
    (normalizedPrefixComparison (Q := Q) L p (liftValue (Q := Q) L f₀ ≫ u))
    E₂ (normalizedPrefixComparison (Q := Q) L p (liftValue (Q := Q) L f₀)) S

/-- The original free prefix cap has exactly its actual normalized target spelling at every original path. -/
theorem imagePrefixComparison_eq_normalized {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    (η : (@FormalHom Q hQ) b c) :
    imagePrefixComparison (Q := Q) L p η = normalizedPrefixComparison (Q := Q) L p (liftValue (Q := Q) L η) := by
  induction p generalizing c with
  | nil =>
    let u := liftValue (Q := Q) L η
    let I := (formalLeftUnitor (Q := Q) η).symm
    let J : u ≅ 𝟙 (L.obj a) ≫ u := ((@Bicategory.leftUnitor B hB _ _) u).symm
    have hMap : liftIso (Q := Q) L I = J :=
      (lift_symmIso (Q := Q) L (formalLeftUnitor (Q := Q) η)).trans
        (congrArg Iso.symm (lift_leftUnitorIso (Q := Q) L η))
    have hRaw :
        (eqToIso (rfl : liftValue (Q := Q) L η = u)).symm ≪≫ liftIso (Q := Q) L I ≪≫
          eqToIso (rfl : liftValue (Q := Q) L (.comp (.id a) η) = 𝟙 (L.obj a) ≫ u) = J := by
      simpa only [eqToIso_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_refl] using hMap
    have h := reindexLiftedComparison (Q := Q) L
      (formalAux_nil (Q := Q) η)
      (congrArg (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η) (formalStandard_nil (Q := Q) a))
      (lift_formalAux (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) η)
      ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) Path.nil) η).trans
        (congrArg (fun r => r ≫ u) (lift_formalStandard (Q := Q) L Path.nil)))
      (rfl : liftValue (Q := Q) L η = u)
      (rfl : liftValue (Q := Q) L (.comp (.id a) η) = 𝟙 (L.obj a) ≫ u)
      (evaluateAux_nil (Q := Q) L u)
      (congrArg (fun r => r ≫ u) (evaluate_nil (Q := Q) L a)) I J hRaw
    have hLeft : imagePrefixComparison (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) η =
        (eqToIso (lift_formalAux (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) η)).symm ≪≫
          liftIso (Q := Q) L (Eq.mpr
            (congrArg₂ (fun r t : (@FormalHom Q hQ) a c =>
              @Iso _ (@formalCategory Q hQ a c) r t)
              (formalAux_nil (Q := Q) η)
              (congrArg (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η)
                (formalStandard_nil (Q := Q) a))) I) ≪≫
          eqToIso ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) Path.nil) η).trans
            (congrArg (fun r => r ≫ u) (lift_formalStandard (Q := Q) L Path.nil))) := by
      have hFormal : formalPrefixComparison (Q := Q)
          (Path.nil : (@Quiver.Path Q hQ) a a) η = Eq.mpr
            (congrArg₂ (fun r t : (@FormalHom Q hQ) a c =>
              @Iso _ (@formalCategory Q hQ a c) r t)
              (formalAux_nil (Q := Q) η)
              (congrArg (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η)
                (formalStandard_nil (Q := Q) a))) I := by
        apply Iso.ext
        exact Subsingleton.elim _ _
      unfold imagePrefixComparison
      exact congrArg
        (fun K : @Iso ((@FormalHom Q hQ) a c) (@formalCategory Q hQ a c)
          (formalAux (Q := Q) Path.nil η)
          (.comp (formalStandard (Q := Q) Path.nil) η) =>
          (eqToIso (lift_formalAux (Q := Q) L Path.nil η)).symm ≪≫ liftIso (Q := Q) L K ≪≫
            eqToIso ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) Path.nil) η).trans
              (congrArg (fun r => r ≫ u) (lift_formalStandard (Q := Q) L Path.nil)))) hFormal
    have hRight : normalizedPrefixComparison (Q := Q) L (Path.nil : (@Quiver.Path Q hQ) a a) u =
        Eq.mpr (congrArg₂
          (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t)
          (evaluateAux_nil (Q := Q) L u)
          (congrArg (fun r => r ≫ u) (evaluate_nil (Q := Q) L a))) J := by
      exact (normalizedPrefixComparison_nil_native (Q := Q) L u).trans
        (iso_mpr_actual_bookends (evaluateAux_nil (Q := Q) L u)
          (congrArg (fun r => r ≫ u) (evaluate_nil (Q := Q) L a)) J).symm
    exact hLeft.trans (h.trans hRight.symm)
  | @cons b₀ b₁ p f ih =>
    let f₀ : (@FormalHom Q hQ) b₀ b₁ := @FreeBicategory.Hom.of Q hQ b₀ b₁ f
    let u := liftValue (Q := Q) L η
    let I : formalAux (Q := Q) p (.comp f₀ η) ≅ .comp (formalAux (Q := Q) p f₀) η :=
      formalPrefixComparison (Q := Q) p (.comp f₀ η) ≪≫
        (formalAssociator (Q := Q) (formalStandard (Q := Q) p) f₀ η).symm ≪≫
        formalWhiskerRightIso (Q := Q) (formalPrefixComparison (Q := Q) p f₀).symm η
    let J : evaluateAux (Q := Q) L p (L.map f ≫ u) ≅ evaluateAux (Q := Q) L p (L.map f) ≫ u :=
      normalizedPrefixComparison (Q := Q) L p (L.map f ≫ u) ≪≫
        (α_ (evaluate (Q := Q) L p) (L.map f) u).symm ≪≫
        whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm u
    have hRaw :
        (eqToIso (lift_formalAux (Q := Q) L p (.comp f₀ η))).symm ≪≫ liftIso (Q := Q) L I ≪≫
          eqToIso ((liftValue_comp (Q := Q) L (formalAux (Q := Q) p f₀) η).trans
            (congrArg (fun r => r ≫ u) (lift_formalAux (Q := Q) L p f₀))) = J :=
      unframedImagePrefixStep (Q := Q) L p f η ih
    have h := reindexLiftedComparison (Q := Q) L
      (formalAux_cons (Q := Q) p f η)
      (congrArg (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η) (formalStandard_cons (Q := Q) p f))
      (lift_formalAux (Q := Q) L (p.cons f) η)
      ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) (p.cons f)) η).trans
        (congrArg (fun r => r ≫ u) (lift_formalStandard (Q := Q) L (p.cons f))))
      (lift_formalAux (Q := Q) L p (.comp f₀ η))
      ((liftValue_comp (Q := Q) L (formalAux (Q := Q) p f₀) η).trans
        (congrArg (fun r => r ≫ u) (lift_formalAux (Q := Q) L p f₀)))
      (evaluateAux_cons (Q := Q) L p f u)
      (congrArg (fun r => r ≫ u) (evaluate_cons (Q := Q) L p f)) I J hRaw
    have hLeft : imagePrefixComparison (Q := Q) L (p.cons f) η =
        (eqToIso (lift_formalAux (Q := Q) L (p.cons f) η)).symm ≪≫
          liftIso (Q := Q) L (Eq.mpr
            (congrArg₂ (fun r t : (@FormalHom Q hQ) a c =>
              @Iso _ (@formalCategory Q hQ a c) r t)
              (formalAux_cons (Q := Q) p f η)
              (congrArg (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η)
                (formalStandard_cons (Q := Q) p f))) I) ≪≫
          eqToIso ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) (p.cons f)) η).trans
            (congrArg (fun r => r ≫ u) (lift_formalStandard (Q := Q) L (p.cons f)))) := by
      have hFormal : formalPrefixComparison (Q := Q) (p.cons f) η = Eq.mpr
          (congrArg₂ (fun r t : (@FormalHom Q hQ) a c =>
            @Iso _ (@formalCategory Q hQ a c) r t)
            (formalAux_cons (Q := Q) p f η)
            (congrArg (fun r => (@FreeBicategory.Hom.comp Q hQ _ _ _) r η)
              (formalStandard_cons (Q := Q) p f))) I := by
        apply Iso.ext
        exact Subsingleton.elim _ _
      unfold imagePrefixComparison
      exact congrArg
        (fun K : @Iso ((@FormalHom Q hQ) a c) (@formalCategory Q hQ a c)
          (formalAux (Q := Q) (p.cons f) η)
          (.comp (formalStandard (Q := Q) (p.cons f)) η) =>
          (eqToIso (lift_formalAux (Q := Q) L (p.cons f) η)).symm ≪≫ liftIso (Q := Q) L K ≪≫
            eqToIso ((liftValue_comp (Q := Q) L (formalStandard (Q := Q) (p.cons f)) η).trans
              (congrArg (fun r => r ≫ u) (lift_formalStandard (Q := Q) L (p.cons f))))) hFormal
    have hRight : normalizedPrefixComparison (Q := Q) L (p.cons f) u =
        Eq.mpr (congrArg₂
          (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t)
          (evaluateAux_cons (Q := Q) L p f u)
          (congrArg (fun r => r ≫ u) (evaluate_cons (Q := Q) L p f))) J := by
      exact (normalizedPrefixComparison_cons_readback (Q := Q) L p f u).trans
        (iso_mpr_actual_bookends (evaluateAux_cons (Q := Q) L p f u)
          (congrArg (fun r => r ≫ u) (evaluate_cons (Q := Q) L p f)) J).symm
    exact hLeft.trans (h.trans hRight.symm)

/-- The normalized prefix comparison respects actual equality reindexing of its final target cell. -/
theorem normalizedPrefixComparison_eqToIso {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    {η θ : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)} (e : η = θ) :
    normalizedPrefixComparison (Q := Q) L p η ≪≫ whiskerLeftIso (evaluate (Q := Q) L p) (eqToIso e) =
      eqToIso (congrArg (evaluateAux (Q := Q) L p) e) ≪≫ normalizedPrefixComparison (Q := Q) L p θ := by
  cases e
  apply Iso.ext
  simp

/-- Every nonempty normalized compositor is exactly the image of the prescribed standard prefix cap. -/
theorem normalizedPseudofunctor_mapComp_cons {a b c d : Q}
    (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c) (f : @Quiver.Hom Q hQ c d) :
    (normalizedPseudofunctor (Q := Q) L).mapComp (toLoc (Q := Q) p) (toLoc (Q := Q) (q.cons f)) =
      (by
        change evaluate (Q := Q) L (p.comp (q.cons f)) ≅
          evaluate (Q := Q) L p ≫ evaluate (Q := Q) L (q.cons f)
        exact eqToIso (evaluate_comp_cons (Q := Q) L p q f) ≪≫
          normalizedPrefixComparison (Q := Q) L p (evaluate (Q := Q) L (q.cons f))) := by
  let η := formalStandard (Q := Q) (q.cons f)
  let Ip := eqToIso (lift_formalStandard (Q := Q) L p)
  let Iq := eqToIso (lift_formalStandard (Q := Q) L (q.cons f))
  let Ia := eqToIso (lift_formalStandard (Q := Q) L (p.comp (q.cons f)))
  let H := eqToIso (congrArg (liftValue (Q := Q) L)
    (formalStandard_comp_cons (Q := Q) p q f))
  let E := eqToIso (lift_formalAux (Q := Q) L p η)
  let K := eqToIso (congrArg (evaluateAux (Q := Q) L p) (lift_formalStandard (Q := Q) L (q.cons f)))
  let M := liftIso (Q := Q) L (formalPrefixComparison (Q := Q) p η)
  let η' := liftValue (Q := Q) L η
  have hPrefix : M ≪≫ whiskerRightIso Ip η' =
      E ≪≫ normalizedPrefixComparison (Q := Q) L p η' := by
    have hPast :
        E.symm ≪≫ M ≪≫ whiskerRightIso Ip η' =
          normalizedPrefixComparison (Q := Q) L p η' := by
      simpa only [E, M, Ip, η'] using
        (imagePrefixComparison_eq_whisker (Q := Q) L p η).symm.trans
          (imagePrefixComparison_eq_normalized (Q := Q) L p η)
    have h := congrArg
      (fun I : evaluateAux (Q := Q) L p η' ≅ evaluate (Q := Q) L p ≫ η' =>
        E ≪≫ I) hPast
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc] using h
  have hFinal : normalizedPrefixComparison (Q := Q) L p η' ≪≫ whiskerLeftIso (evaluate (Q := Q) L p) Iq =
      K ≪≫ normalizedPrefixComparison (Q := Q) L p (evaluate (Q := Q) L (q.cons f)) :=
    normalizedPrefixComparison_eqToIso (Q := Q) L p (lift_formalStandard (Q := Q) L (q.cons f))
  have hEquality : Ia.symm ≪≫ H ≪≫ E ≪≫ K =
      eqToIso (evaluate_comp_cons (Q := Q) L p q f) := by
    exact completeEqualityIsoChain
      (lift_formalStandard (Q := Q) L (p.comp (q.cons f)))
      (congrArg (liftValue (Q := Q) L) (formalStandard_comp_cons (Q := Q) p q f))
      (lift_formalAux (Q := Q) L p η)
      (congrArg (evaluateAux (Q := Q) L p) (lift_formalStandard (Q := Q) L (q.cons f)))
      (evaluate_comp_cons (Q := Q) L p q f)
  change Ia.symm ≪≫
    (structuralEvaluation (Q := Q) L).mapComp (toLoc (Q := Q) p) (toLoc (Q := Q) (q.cons f)) ≪≫
    whiskerRightIso Ip η' ≪≫ whiskerLeftIso (evaluate (Q := Q) L p) Iq = _
  rw [structuralEvaluation_mapComp, formalConcatComparison]
  rw [lift_transIso]
  have hH :
      liftIso (Q := Q) L (eqToIso (formalStandard_comp_cons (Q := Q) p q f)) = H :=
    lift_eqToIso (Q := Q) L (formalStandard_comp_cons (Q := Q) p q f)
  rw [hH]
  simp only [_root_.id]
  refine (flattenCompleteIsoWord Ia.symm H M (whiskerRightIso Ip η')
    (whiskerLeftIso (evaluate (Q := Q) L p) Iq)).trans ?_
  calc
    Ia.symm ≪≫ H ≪≫ M ≪≫ whiskerRightIso Ip η' ≪≫ whiskerLeftIso (evaluate (Q := Q) L p) Iq =
        Ia.symm ≪≫ H ≪≫ E ≪≫ normalizedPrefixComparison (Q := Q) L p η' ≪≫
          whiskerLeftIso (evaluate (Q := Q) L p) Iq := by
      exact replaceCompleteIsoMiddle Ia.symm H M (whiskerRightIso Ip η') E
        (normalizedPrefixComparison (Q := Q) L p η')
        (whiskerLeftIso (evaluate (Q := Q) L p) Iq) hPrefix
    _ = Ia.symm ≪≫ H ≪≫ E ≪≫ K ≪≫
        normalizedPrefixComparison (Q := Q) L p (evaluate (Q := Q) L (q.cons f)) := by rw [hFinal]
    _ = eqToIso (evaluate_comp_cons (Q := Q) L p q f) ≪≫
        normalizedPrefixComparison (Q := Q) L p (evaluate (Q := Q) L (q.cons f)) := by
      exact appendCompleteFourIsoEquality Ia.symm H E K
        (normalizedPrefixComparison (Q := Q) L p (evaluate (Q := Q) L (q.cons f)))
        (eqToIso (evaluate_comp_cons (Q := Q) L p q f)) hEquality

/-- An actual one-cell isomorphism cancels through the inverse associator with its two right whiskers. -/
theorem associator_whiskerRight_conjugation {a b c d : B}
    {f f' : a ⟶ b} (I : f ≅ f') (g : b ⟶ c) (h : c ⟶ d) :
    whiskerRightIso I (g ≫ h) ≪≫ (α_ f' g h).symm ≪≫
      whiskerRightIso (whiskerRightIso I g).symm h = (α_ f g h).symm := by
  apply Iso.ext
  dsimp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso]
  rw [← Category.assoc, associator_inv_naturality_left]
  simp [Category.assoc, ← comp_whiskerRight]

/-- The two actual endpoint isomorphisms exchange their whisker order by the original bicategory interchange law. -/
theorem whiskerIso_exchange {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c}
    (I : f ≅ f') (J : g ≅ g') :
    whiskerRightIso I g ≪≫ whiskerLeftIso f' J =
      whiskerLeftIso f J ≪≫ whiskerRightIso I g' := by
  apply Iso.ext
  simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom] using
    (whisker_exchange I.hom J.hom).symm

/-- Right whiskering preserves the entire composite Iso, including its inverse and caps. -/
private theorem whiskerRightIso_trans_value {a b c : B} {f g h : a ⟶ b}
    (I : f ≅ g) (J : g ≅ h) (k : b ⟶ c) :
    whiskerRightIso (I ≪≫ J) k = whiskerRightIso I k ≪≫ whiskerRightIso J k := by
  apply Iso.ext
  simp only [whiskerRightIso_hom, Iso.trans_hom, comp_whiskerRight]

/-- The same two actual gauges exchange by the original full bicategory interchange law. -/
private theorem completeRightGaugeFactor {a b c : B}
    {z : a ⟶ c} {x x' x'' : a ⟶ b} {y y' : b ⟶ c}
    (M : z ≅ x ≫ y) (I : x ≅ x') (V : x' ≅ x'') (J : y ≅ y') :
    M ≪≫ whiskerRightIso (I ≪≫ V) y ≪≫ whiskerLeftIso x'' J =
      (M ≪≫ whiskerRightIso I y ≪≫ whiskerLeftIso x' J) ≪≫ whiskerRightIso V y' := by
  rw [whiskerRightIso_trans_value]
  simp only [Iso.trans_assoc]
  rw [whiskerIso_exchange]

/-- The complete prefixed right-gauge factorization holds before any native evaluator value is applied. -/
private theorem prefixedCompleteRightGaugeFactor {a b c : B}
    {w z : a ⟶ c} {x x' x'' : a ⟶ b} {y y' : b ⟶ c}
    (E : w ≅ z) (M : z ≅ x ≫ y) (I : x ≅ x') (V : x' ≅ x'') (J : y ≅ y') :
    E ≪≫ M ≪≫ whiskerRightIso (I ≪≫ V) y ≪≫ whiskerLeftIso x'' J =
      (E ≪≫ M ≪≫ whiskerRightIso I y ≪≫ whiskerLeftIso x' J) ≪≫ whiskerRightIso V y' := by
  exact (congrArg (fun K => E ≪≫ K) (completeRightGaugeFactor M I V J)).trans
    (Iso.trans_assoc E _ _).symm

variable (zero : ∀ a : Q, @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
  (unitor : ∀ a : Q,
    @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
      (hB.homCategory (L.obj a) (L.obj a)) (zero a)
      (@CategoryStruct.id B hB.toCategoryStruct (L.obj a)))

/-- The prescribed weak empty value and the source's unchanged nonempty standard values. -/
def prescribedValue : ∀ {a b : Q}, (@Quiver.Path Q hQ) a b → (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b))
  | a, _, .nil => zero a
  | _, _, .cons p f => evaluateAux (Q := Q) L p (L.map f)

/-- The prescribed empty value is the same given weak value. -/
theorem prescribedValue_nil (a : Q) :
    prescribedValue (Q := Q) L zero (Path.nil : (@Quiver.Path Q hQ) a a) = zero a := by
  simp only [prescribedValue]

/-- The prescribed nonempty value is the original unchanged right-biased value. -/
theorem prescribedValue_cons {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    (f : @Quiver.Hom Q hQ b c) :
    prescribedValue (Q := Q) L zero (p.cons f) = evaluateAux (Q := Q) L p (L.map f) := by
  simp only [prescribedValue]

/-- The actual weak empty comparison, with identity comparisons at every nonempty standard value. -/
def normalizedValueComparison : ∀ {a b : Q} (p : (@Quiver.Path Q hQ) a b),
    evaluate (Q := Q) L p ≅ prescribedValue (Q := Q) L zero p
  | a, _, .nil => by
      change @CategoryStruct.id B hB.toCategoryStruct (L.obj a) ≅ zero a
      exact (unitor a).symm
  | _, _, .cons p f => by
      change evaluateAux (Q := Q) L p (L.map f) ≅ evaluateAux (Q := Q) L p (L.map f)
      exact Iso.refl (evaluateAux (Q := Q) L p (L.map f))

/-- The same complete weak empty comparison is reindexed by both actual empty evaluation equalities. -/
private theorem normalizedValueComparison_nil_mpr (a : Q) :
    normalizedValueComparison (Q := Q) L zero unitor (Path.nil : (@Quiver.Path Q hQ) a a) =
      Eq.mpr (congrArg₂
        (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj a)) r t)
        (evaluate_nil (Q := Q) L a) (prescribedValue_nil (Q := Q) L zero a))
        (unitor a).symm := by
  have h : HEq
      (normalizedValueComparison (Q := Q) L zero unitor
        (Path.nil : (@Quiver.Path Q hQ) a a)) (unitor a).symm := by
    unfold normalizedValueComparison
    rfl
  exact iso_mpr_of_wholeHEq
    (evaluate_nil (Q := Q) L a) (prescribedValue_nil (Q := Q) L zero a) _ _ h

/-- A nonempty complete value comparison is the actual equality between its two unchanged values. -/
private theorem normalizedValueComparison_cons_eqToIso {a b c : Q}
    (p : (@Quiver.Path Q hQ) a b) (f : @Quiver.Hom Q hQ b c) :
    normalizedValueComparison (Q := Q) L zero unitor (p.cons f) =
      eqToIso ((evaluate_cons (Q := Q) L p f).trans
        (prescribedValue_cons (Q := Q) L zero p f).symm) := by
  have h : HEq (normalizedValueComparison (Q := Q) L zero unitor (p.cons f))
      (Iso.refl (evaluateAux (Q := Q) L p (L.map f))) := by
    unfold normalizedValueComparison
    rfl
  exact (iso_mpr_of_wholeHEq (evaluate_cons (Q := Q) L p f)
    (prescribedValue_cons (Q := Q) L zero p f) _ _ h).trans
    (iso_mpr_refl_eqToIso (evaluate_cons (Q := Q) L p f)
      (prescribedValue_cons (Q := Q) L zero p f))

/-- The actual prescribed singleton value, retaining its original input and target dictionary. -/
private theorem prescribedValue_singleton_native {a b : Q} (f : @Quiver.Hom Q hQ a b) :
    prescribedValue (Q := Q) L zero f.toPath = L.map f := by
  simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]

/-- The actual prescribed pair value keeps both original factors. -/
private theorem prescribedValue_pair_native {a b c : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) :
    prescribedValue (Q := Q) L zero (f.toPath.cons g) = L.map f ≫ L.map g := by
  simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]

/-- Both actual singleton values are compared by their proved native equality, not an unframed identity. -/
private theorem normalizedValueComparison_singleton_native {a b : Q} (f : @Quiver.Hom Q hQ a b) :
    normalizedValueComparison (Q := Q) L zero unitor f.toPath =
      eqToIso ((evaluate_toPath (Q := Q) L f).trans
        (prescribedValue_singleton_native (Q := Q) L zero f).symm) := by
  simpa only [Quiver.Hom.toPath] using
    normalizedValueComparison_cons_eqToIso (Q := Q) L zero unitor
      (Path.nil : (@Quiver.Path Q hQ) a a) f

/-- The pair comparison retains the proved equality of its two complete nonempty values. -/
private theorem normalizedValueComparison_pair_native {a b c : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) :
    normalizedValueComparison (Q := Q) L zero unitor (f.toPath.cons g) =
      eqToIso ((evaluate_pair (Q := Q) L f g).trans
        (prescribedValue_pair_native (Q := Q) L zero f g).symm) :=
  normalizedValueComparison_cons_eqToIso (Q := Q) L zero unitor f.toPath g

/-- The source-prescribed standard prefix comparison retains the actual weak empty comparison. -/
def weakPrefixComparison
    (unitor : ∀ a : Q,
      @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
        (hB.homCategory (L.obj a) (L.obj a)) (zero a)
        (@CategoryStruct.id B hB.toCategoryStruct (L.obj a))) :
    ∀ {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    (η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)),
    evaluateAux (Q := Q) L p η ≅ prescribedValue (Q := Q) L zero p ≫ η
  | a, _, c, .nil, η => by
      have hSource := evaluateAux_nil (Q := Q) L η
      have hTarget := congrArg (fun r => r ≫ η) (prescribedValue_nil (Q := Q) L zero a)
      exact Eq.mpr
        (congrArg₂ (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) x y) hSource hTarget)
        (((@Bicategory.leftUnitor B hB _ _) η).symm ≪≫
          (@whiskerRightIso B hB _ _ _ _ _) (unitor a).symm η)
  | a, _, c, .cons p f, η => by
      have hSource := evaluateAux_cons (Q := Q) L p f η
      have hTarget := congrArg (fun r => r ≫ η) (prescribedValue_cons (Q := Q) L zero p f)
      exact Eq.mpr
        (congrArg₂ (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) x y) hSource hTarget)
        (weakPrefixComparison unitor p (L.map f ≫ η) ≪≫
          ((@Bicategory.associator B hB _ _ _ _)
            (prescribedValue (Q := Q) L zero p) (L.map f) η).symm ≪≫
          (@whiskerRightIso B hB _ _ _ _ _) (weakPrefixComparison unitor p (L.map f)).symm η)

/-- All repeated weak-empty bookends cancel by actual associator naturality, leaving the one specified value
comparison. -/
theorem weakPrefixComparison_eq_normalized {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    (η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)) :
    weakPrefixComparison (Q := Q) L zero unitor p η = normalizedPrefixComparison (Q := Q) L p η ≪≫
      whiskerRightIso (normalizedValueComparison (Q := Q) L zero unitor p) η := by
  induction p generalizing c with
  | nil =>
    let I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
        (hB.homCategory (L.obj a) (L.obj c)) η (𝟙 (L.obj a) ≫ η) :=
      ((@Bicategory.leftUnitor B hB _ _) η).symm
    let J : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
        (hB.homCategory (L.obj a) (L.obj c)) (𝟙 (L.obj a) ≫ η) (zero a ≫ η) :=
      whiskerRightIso (unitor a).symm η
    let hx := evaluateAux_nil (Q := Q) L η
    let hy := congrArg (fun r => r ≫ η) (evaluate_nil (Q := Q) L a)
    let hz := congrArg (fun r => r ≫ η) (prescribedValue_nil (Q := Q) L zero a)
    have hWeak : weakPrefixComparison (Q := Q) L zero unitor
        (Path.nil : (@Quiver.Path Q hQ) a a) η = Eq.mpr
          (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hz) (I ≪≫ J) := by
      have h : HEq (weakPrefixComparison (Q := Q) L zero unitor
          (Path.nil : (@Quiver.Path Q hQ) a a) η) (I ≪≫ J) := by
        conv_lhs => unfold weakPrefixComparison
        exact heq_mpr_wholeValue _ _
      exact iso_mpr_of_wholeHEq hx hz _ _ h
    have hNorm : normalizedPrefixComparison (Q := Q) L
        (Path.nil : (@Quiver.Path Q hQ) a a) η = Eq.mpr
          (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hy) I :=
      (normalizedPrefixComparison_nil_native (Q := Q) L η).trans
        (iso_mpr_actual_bookends hx hy I).symm
    have hValue : whiskerRightIso (normalizedValueComparison (Q := Q) L zero unitor
        (Path.nil : (@Quiver.Path Q hQ) a a)) η = Eq.mpr
          (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hy hz) J := by
      have h := congrArg
        (fun K : evaluate (Q := Q) L Path.nil ≅ prescribedValue (Q := Q) L zero Path.nil =>
          whiskerRightIso K η) (normalizedValueComparison_nil_mpr (Q := Q) L zero unitor a)
      exact h.trans (whiskerRightIso_mpr_whole
        (evaluate_nil (Q := Q) L a) (prescribedValue_nil (Q := Q) L zero a) (unitor a).symm η)
    have hComp := transportBothEndpoints_comp hx hy hz I J
    exact hWeak.trans (hComp.trans
      (congrArg₂ (fun K V => K ≪≫ V) hNorm.symm hValue.symm))
  | @cons b₀ b₁ p f ih =>
    let V := normalizedValueComparison (Q := Q) L zero unitor p
    have hCons : normalizedValueComparison (Q := Q) L zero unitor (p.cons f) =
        Iso.refl (evaluateAux (Q := Q) L p (L.map f)) := by
      rfl
    have hRefl : whiskerRightIso (Iso.refl (evaluateAux (Q := Q) L p (L.map f))) η =
        Iso.refl (evaluateAux (Q := Q) L p (L.map f) ≫ η) := by
      apply Iso.ext
      simp only [whiskerRightIso_hom, Iso.refl_hom, id_whiskerRight]
    have hRight :
        whiskerRightIso
            (normalizedPrefixComparison (Q := Q) L p (L.map f) ≪≫
              whiskerRightIso V (L.map f)).symm η =
          whiskerRightIso (whiskerRightIso V (L.map f)).symm η ≪≫
            whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm η := by
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
        whiskerRightIso_hom, whiskerRightIso_inv, comp_whiskerRight]
    have hStep :
        weakPrefixComparison (Q := Q) L zero unitor p (L.map f ≫ η) ≪≫
          (α_ (prescribedValue (Q := Q) L zero p) (L.map f) η).symm ≪≫
          whiskerRightIso (weakPrefixComparison (Q := Q) L zero unitor p (L.map f)).symm η =
        normalizedPrefixComparison (Q := Q) L p (L.map f ≫ η) ≪≫
          (α_ (evaluate (Q := Q) L p) (L.map f) η).symm ≪≫
          whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm η := by
      rw [ih, ih]
      rw [hRight]
      simpa only [Iso.trans_assoc] using congrArg
        (fun I : evaluate (Q := Q) L p ≫ (L.map f ≫ η) ≅
            (evaluate (Q := Q) L p ≫ L.map f) ≫ η =>
          normalizedPrefixComparison (Q := Q) L p (L.map f ≫ η) ≪≫ I ≪≫
            whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm η)
        (associator_whiskerRight_conjugation V (L.map f) η)

    let I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
        (hB.homCategory (L.obj a) (L.obj c))
        (evaluateAux (Q := Q) L p (L.map f ≫ η)) (evaluateAux (Q := Q) L p (L.map f) ≫ η) :=
      weakPrefixComparison (Q := Q) L zero unitor p (L.map f ≫ η) ≪≫
        (α_ (prescribedValue (Q := Q) L zero p) (L.map f) η).symm ≪≫
        whiskerRightIso (weakPrefixComparison (Q := Q) L zero unitor p (L.map f)).symm η
    let J : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
        (hB.homCategory (L.obj a) (L.obj c))
        (evaluateAux (Q := Q) L p (L.map f ≫ η)) (evaluateAux (Q := Q) L p (L.map f) ≫ η) :=
      normalizedPrefixComparison (Q := Q) L p (L.map f ≫ η) ≪≫
        (α_ (evaluate (Q := Q) L p) (L.map f) η).symm ≪≫
        whiskerRightIso (normalizedPrefixComparison (Q := Q) L p (L.map f)).symm η
    let hx := evaluateAux_cons (Q := Q) L p f η
    let hy := congrArg (fun r => r ≫ η) (evaluate_cons (Q := Q) L p f)
    let hz := congrArg (fun r => r ≫ η) (prescribedValue_cons (Q := Q) L zero p f)
    have hWeak : weakPrefixComparison (Q := Q) L zero unitor (p.cons f) η = Eq.mpr
        (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hz) I := by
      have h : HEq (weakPrefixComparison (Q := Q) L zero unitor (p.cons f) η) I := by
        conv_lhs => unfold weakPrefixComparison
        exact heq_mpr_wholeValue _ _
      exact iso_mpr_of_wholeHEq hx hz _ _ h
    have hNorm : normalizedPrefixComparison (Q := Q) L (p.cons f) η = Eq.mpr
        (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hy) J :=
      (normalizedPrefixComparison_cons_readback (Q := Q) L p f η).trans
        (iso_mpr_actual_bookends hx hy J).symm
    have hStepWhole : I = J := hStep
    have hCast := congrArg
      (fun K : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
        (hB.homCategory (L.obj a) (L.obj c))
        (evaluateAux (Q := Q) L p (L.map f ≫ η)) (evaluateAux (Q := Q) L p (L.map f) ≫ η) =>
        Eq.mpr (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hz) K) hStepWhole
    have hValMpr : normalizedValueComparison (Q := Q) L zero unitor (p.cons f) = Eq.mpr
        (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b₁) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj b₁)) r t)
          (evaluate_cons (Q := Q) L p f) (prescribedValue_cons (Q := Q) L zero p f))
        (Iso.refl (evaluateAux (Q := Q) L p (L.map f))) :=
      @iso_mpr_of_wholeHEq
        (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b₁))
        (hB.homCategory (L.obj a) (L.obj b₁))
        (evaluate (Q := Q) L (p.cons f)) (evaluateAux (Q := Q) L p (L.map f))
        (prescribedValue (Q := Q) L zero (p.cons f)) (evaluateAux (Q := Q) L p (L.map f))
        (evaluate_cons (Q := Q) L p f) (prescribedValue_cons (Q := Q) L zero p f)
        (normalizedValueComparison (Q := Q) L zero unitor (p.cons f))
        (Iso.refl (evaluateAux (Q := Q) L p (L.map f))) (heq_of_eq hCons)
    have hValue : whiskerRightIso (normalizedValueComparison (Q := Q) L zero unitor (p.cons f)) η =
        Eq.mpr (congrArg₂
          (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hy hz)
          (Iso.refl (evaluateAux (Q := Q) L p (L.map f) ≫ η)) := by
      have h := congrArg
        (fun K : evaluate (Q := Q) L (p.cons f) ≅ prescribedValue (Q := Q) L zero (p.cons f) =>
          whiskerRightIso K η) hValMpr
      have hWhisker := whiskerRightIso_mpr_whole
        (evaluate_cons (Q := Q) L p f) (prescribedValue_cons (Q := Q) L zero p f)
        (Iso.refl (evaluateAux (Q := Q) L p (L.map f))) η
      have hReflCast := congrArg
        (fun K : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
          (hB.homCategory (L.obj a) (L.obj c))
          (evaluateAux (Q := Q) L p (L.map f) ≫ η) (evaluateAux (Q := Q) L p (L.map f) ≫ η) =>
          Eq.mpr (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hy hz) K) hRefl
      exact h.trans (hWhisker.trans hReflCast)
    have hComp := transportBothEndpoints_comp hx hy hz J
      (Iso.refl (evaluateAux (Q := Q) L p (L.map f) ≫ η))
    have hCompose : Eq.mpr
        (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hz) J =
        Eq.mpr (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
          @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hy) J ≪≫
          Eq.mpr (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hy hz)
            (Iso.refl (evaluateAux (Q := Q) L p (L.map f) ≫ η)) := by
      have h := congrArg
        (fun K : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
          (hB.homCategory (L.obj a) (L.obj c))
          (evaluateAux (Q := Q) L p (L.map f ≫ η)) (evaluateAux (Q := Q) L p (L.map f) ≫ η) =>
          Eq.mpr (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
            @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hz) K) (Iso.trans_refl J)
      exact h.symm.trans hComp
    exact hWeak.trans (hCast.trans (hCompose.trans
      (congrArg₂ (fun K V => K ≪≫ V) hNorm.symm hValue.symm)))

/-- The given weak prefix cap respects actual equality reindexing of its final target cell. -/
theorem weakPrefixComparison_eqToIso {a b c : Q} (p : (@Quiver.Path Q hQ) a b)
    {η θ : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)} (e : η = θ) :
    weakPrefixComparison (Q := Q) L zero unitor p η ≪≫
        whiskerLeftIso (prescribedValue (Q := Q) L zero p) (eqToIso e) =
      eqToIso (congrArg (evaluateAux (Q := Q) L p) e) ≪≫ weakPrefixComparison (Q := Q) L zero unitor p θ := by
  cases e
  apply Iso.ext
  simp

/-- One generating arrow has no remaining weak-empty insertion in its prefix compositor. -/
theorem weakPrefixComparison_singleton {a b c : Q}
    (f : @Quiver.Hom Q hQ a b)
    (η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c)) :
    weakPrefixComparison (Q := Q) L zero unitor f.toPath η =
      (by
        have hSource : evaluateAux (Q := Q) L (f.toPath) η = L.map f ≫ η := by
          simp only [Quiver.Hom.toPath, evaluateAux_cons, evaluateAux_nil]
        have hValue : prescribedValue (Q := Q) L zero (f.toPath) = L.map f := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]
        have hTarget : prescribedValue (Q := Q) L zero (f.toPath) ≫ η = L.map f ≫ η :=
          congrArg
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
              @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj b) (L.obj c) l η) hValue
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj c)) x y) hSource hTarget)
          (@Iso.refl (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
          (hB.homCategory (L.obj a) (L.obj c)) (L.map f ≫ η))) := by
  have hx := evaluateAux_singleton_native (Q := Q) L f η
  have hn := congrArg (fun r => r ≫ η) (evaluate_toPath (Q := Q) L f)
  have hp := congrArg (fun r => r ≫ η) (prescribedValue_singleton_native (Q := Q) L zero f)
  have hW : whiskerRightIso (normalizedValueComparison (Q := Q) L zero unitor f.toPath) η =
      eqToIso (hn.trans hp.symm) := by
    have h := congrArg
      (fun I : evaluate (Q := Q) L f.toPath ≅ prescribedValue (Q := Q) L zero f.toPath =>
        whiskerRightIso I η) (normalizedValueComparison_singleton_native (Q := Q) L zero unitor f)
    exact h.trans (targetWhiskerRightIso_eqToIso _ _)
  have hN := normalizedPrefixComparison_singleton_native (Q := Q) L f η
  have h := (weakPrefixComparison_eq_normalized (Q := Q) L zero unitor f.toPath η).trans
    (congrArg₂ (fun I J => I ≪≫ J) hN hW)
  exact h.trans ((appendCompleteTargetBookend hx hn hp (Iso.refl (L.map f ≫ η))).trans
    (iso_mpr_actual_bookends hx hp (Iso.refl (L.map f ≫ η))).symm)

/-- Two generating arrows have precisely the target inverse associator as their prefix compositor. -/
theorem weakPrefixComparison_pair {a b c d : Q} (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c)
    (η : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d)) :
    weakPrefixComparison (Q := Q) L zero unitor (f.toPath.cons g) η =
      (by
        have hSource : evaluateAux (Q := Q) L (f.toPath.cons g) η = L.map f ≫ (L.map g ≫ η) := by
          simp only [Quiver.Hom.toPath, evaluateAux_cons, evaluateAux_nil]
        have hValue : prescribedValue (Q := Q) L zero (f.toPath.cons g) = L.map f ≫ L.map g := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]
        have hTarget : prescribedValue (Q := Q) L zero (f.toPath.cons g) ≫ η = (L.map f ≫ L.map g) ≫ η :=
          congrArg
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
              @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj c) (L.obj d) l η) hValue
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj d)) x y) hSource hTarget)
          ((@Bicategory.associator B hB (L.obj a) (L.obj b) (L.obj c) (L.obj d)
          (L.map f) (L.map g) η).symm)) := by
  have hx := evaluateAux_pair_native (Q := Q) L f g η
  have hn := congrArg (fun r => r ≫ η) (evaluate_pair (Q := Q) L f g)
  have hp := congrArg (fun r => r ≫ η) (prescribedValue_pair_native (Q := Q) L zero f g)
  have hW : whiskerRightIso (normalizedValueComparison (Q := Q) L zero unitor (f.toPath.cons g)) η =
      eqToIso (hn.trans hp.symm) := by
    have h := congrArg
      (fun I : evaluate (Q := Q) L (f.toPath.cons g) ≅
          prescribedValue (Q := Q) L zero (f.toPath.cons g) => whiskerRightIso I η)
      (normalizedValueComparison_pair_native (Q := Q) L zero unitor f g)
    exact h.trans (targetWhiskerRightIso_eqToIso _ _)
  have hN := normalizedPrefixComparison_pair_native (Q := Q) L f g η
  have h := (weakPrefixComparison_eq_normalized (Q := Q) L zero unitor (f.toPath.cons g) η).trans
    (congrArg₂ (fun I J => I ≪≫ J) hN hW)
  exact h.trans ((appendCompleteTargetBookend hx hn hp (α_ (L.map f) (L.map g) η).symm).trans
    (iso_mpr_actual_bookends hx hp (α_ (L.map f) (L.map g) η).symm).symm)

/-- The actual map isomorphism changes only the weak empty value. -/
def valueComparison (L : @Prefunctor Q hQ B hB.toQuiver)
    (zero : ∀ a : Q, @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
    (unitor : ∀ a : Q,
      @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
        (hB.homCategory (L.obj a) (L.obj a)) (zero a)
        (@CategoryStruct.id B hB.toCategoryStruct (L.obj a))) : ∀ {a b : Q} (p : (@Quiver.Path Q hQ) a b),
    (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) p) ≅
      prescribedValue (Q := Q) L zero p
  | a, _, .nil => by
      change @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
        (hB.homCategory (L.obj a) (L.obj a))
        (@CategoryStruct.id B hB.toCategoryStruct (L.obj a)) (zero a)
      exact (unitor a).symm
  | _, _, .cons p f => by
      change liftValue (Q := Q) L
          (formalAux (Q := Q) p ((@FreeBicategory.Hom.of Q hQ _ _) f)) ≅
        evaluateAux (Q := Q) L p (L.map f)
      exact eqToIso (lift_formalAux (Q := Q) L p
        ((@FreeBicategory.Hom.of Q hQ _ _) f))

/-- The actual value gauge factors through the proved normalized value and its one weak-empty comparison. -/
theorem valueComparison_eq_normalized {a b : Q} (p : (@Quiver.Path Q hQ) a b) :
    valueComparison (Q := Q) L zero unitor p = eqToIso (structuralEvaluation_map (Q := Q) L p) ≪≫
      normalizedValueComparison (Q := Q) L zero unitor p := by
  cases p with
  | nil =>
    change (unitor a).symm = Iso.refl _ ≪≫ (unitor a).symm
    simp
  | cons p f =>
    change eqToIso (lift_formalAux (Q := Q) L p ((@FreeBicategory.Hom.of Q hQ _ _) f)) =
      eqToIso (lift_formalAux (Q := Q) L p ((@FreeBicategory.Hom.of Q hQ _ _) f)) ≪≫ Iso.refl _
    simp

/-- Every native law is derived from the actual free evaluation and its chosen value comparison. -/
def prescribedPseudofunctor (L : @Prefunctor Q hQ B hB.toQuiver)
    (zero : ∀ a : Q, @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
    (unitor : ∀ a : Q,
      @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj a))
        (hB.homCategory (L.obj a) (L.obj a)) (zero a)
        (@CategoryStruct.id B hB.toCategoryStruct (L.obj a))) :
    @Pseudofunctor (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ) B hB :=
  (structuralEvaluation (Q := Q) L).replaceMapViaIso
    (fun f => prescribedValue (Q := Q) L zero (underlyingPath (Q := Q) f))
    (fun {a b} f => by
      change @Iso
        (@Quiver.Hom B hB.toQuiver
          (L.obj (pathObject (Q := Q) a)) (L.obj (pathObject (Q := Q) b)))
        (hB.homCategory (L.obj (pathObject (Q := Q) a)) (L.obj (pathObject (Q := Q) b)))
        (liftValue (Q := Q) L (formalStandard (Q := Q) (underlyingPath (Q := Q) f)))
        (prescribedValue (Q := Q) L zero (underlyingPath (Q := Q) f))
      exact valueComparison (Q := Q) L zero unitor (underlyingPath (Q := Q) f))

/-- The complete weak-value evaluator retains the same original object map. -/
theorem prescribedPseudofunctor_obj (a : Q) :
    (prescribedPseudofunctor (Q := Q) L zero unitor).obj (locObj (Q := Q) a) = L.obj a := rfl

/-- The new native map is exactly the prescribed weak/nonempty source value. -/
theorem prescribedPseudofunctor_map {a b : Q} (p : (@Quiver.Path Q hQ) a b) :
    (prescribedPseudofunctor (Q := Q) L zero unitor).map (toLoc (Q := Q) p) =
      prescribedValue (Q := Q) L zero p := rfl

/-- The whole identity comparison is exactly the given weak empty comparison. -/
theorem prescribedPseudofunctor_mapId (a : Q) :
    (prescribedPseudofunctor (Q := Q) L zero unitor).mapId
      (locObj (Q := Q) a) =
      unitor a := by
  change (unitor a).symm.symm ≪≫
    (structuralEvaluation (Q := Q) L).mapId (locObj (Q := Q) a) = unitor a
  rw [structuralEvaluation_mapId]
  apply Iso.ext
  exact Category.comp_id _

/-- Every nonempty native compositor has precisely the source-prescribed weak prefix comparison. -/
theorem prescribedPseudofunctor_mapComp_cons {a b c d : Q}
    (p : (@Quiver.Path Q hQ) a b) (q : (@Quiver.Path Q hQ) b c) (f : @Quiver.Hom Q hQ c d) :
    (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp (toLoc (Q := Q) p) (toLoc (Q := Q) (q.cons f)) =
      (by
        change evaluate (Q := Q) L (p.comp (q.cons f)) ≅
          prescribedValue (Q := Q) L zero p ≫ evaluate (Q := Q) L (q.cons f)
        exact eqToIso (evaluate_comp_cons (Q := Q) L p q f) ≪≫
          weakPrefixComparison (Q := Q) L zero unitor p
            (evaluate (Q := Q) L (q.cons f))) := by
  let u := (structuralEvaluation (Q := Q) L).map (toLoc (Q := Q) (q.cons f))
  let Ip := eqToIso (structuralEvaluation_map (Q := Q) L p)
  let Iq := eqToIso (structuralEvaluation_map (Q := Q) L (q.cons f))
  let Ia := eqToIso (structuralEvaluation_map (Q := Q) L (p.comp (q.cons f)))
  let V := normalizedValueComparison (Q := Q) L zero unitor p
  let M := (structuralEvaluation (Q := Q) L).mapComp
    (toLoc (Q := Q) p) (toLoc (Q := Q) (q.cons f))
  have hNormal : Ia.symm ≪≫ M ≪≫ whiskerRightIso Ip u ≪≫
      whiskerLeftIso (evaluate (Q := Q) L p) Iq =
      eqToIso (evaluate_comp_cons (Q := Q) L p q f) ≪≫
        normalizedPrefixComparison (Q := Q) L p (evaluate (Q := Q) L (q.cons f)) := by
    change (normalizedPseudofunctor (Q := Q) L).mapComp
      (toLoc (Q := Q) p) (toLoc (Q := Q) (q.cons f)) = _
    exact normalizedPseudofunctor_mapComp_cons (Q := Q) L p q f
  have hFactor : Ia.symm ≪≫ M ≪≫ whiskerRightIso (Ip ≪≫ V) u ≪≫
      whiskerLeftIso (prescribedValue (Q := Q) L zero p) Iq =
      (Ia.symm ≪≫ M ≪≫ whiskerRightIso Ip u ≪≫
        whiskerLeftIso (evaluate (Q := Q) L p) Iq) ≪≫
          whiskerRightIso V (evaluate (Q := Q) L (q.cons f)) := by
    exact prefixedCompleteRightGaugeFactor Ia.symm M Ip V Iq
  have hFinish := congrArg
    (fun I : evaluate (Q := Q) L (p.comp (q.cons f)) ≅
        evaluate (Q := Q) L p ≫ evaluate (Q := Q) L (q.cons f) =>
      I ≪≫ whiskerRightIso V (evaluate (Q := Q) L (q.cons f))) hNormal
  have hNative := hFactor.trans hFinish
  let E : (@Quiver.Path Q hQ) a d →
      @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) :=
    fun r => evaluate (Q := Q) L r
  let Z : (@Quiver.Path Q hQ) a d →
      @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) :=
    fun r => prescribedValue (Q := Q) L zero r
  have hPath : p.comp (q.cons f) = (p.comp q).cons f := by
    simp only [Path.comp_cons]
  have hEval : E (p.comp (q.cons f)) = evaluateAux (Q := Q) L (p.comp q) (L.map f) :=
    (congrArg E hPath).trans (evaluate_cons (Q := Q) L (p.comp q) f)
  have hPres : Z (p.comp (q.cons f)) = evaluateAux (Q := Q) L (p.comp q) (L.map f) :=
    (congrArg Z hPath).trans (prescribedValue_cons (Q := Q) L zero (p.comp q) f)
  let eC : evaluate (Q := Q) L (p.comp (q.cons f)) =
      prescribedValue (Q := Q) L zero (p.comp (q.cons f)) := hEval.trans hPres.symm
  let eG : evaluate (Q := Q) L (q.cons f) = prescribedValue (Q := Q) L zero (q.cons f) :=
    (evaluate_cons (Q := Q) L q f).trans (prescribedValue_cons (Q := Q) L zero q f).symm
  have hConcatV : normalizedValueComparison (Q := Q) L zero unitor (p.comp (q.cons f)) =
      eqToIso eC := by
    exact reindexNativeNonemptyComparison E Z
      (fun r => normalizedValueComparison (Q := Q) L zero unitor r) hPath
      (evaluate_cons (Q := Q) L (p.comp q) f)
      (prescribedValue_cons (Q := Q) L zero (p.comp q) f)
      (normalizedValueComparison_cons_eqToIso (Q := Q) L zero unitor (p.comp q) f)
  have hSecondV : normalizedValueComparison (Q := Q) L zero unitor (q.cons f) =
      eqToIso eG := normalizedValueComparison_cons_eqToIso (Q := Q) L zero unitor q f
  let R : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (evaluate (Q := Q) L (p.comp (q.cons f)))
      (prescribedValue (Q := Q) L zero p ≫ evaluate (Q := Q) L (q.cons f)) :=
    eqToIso (evaluate_comp_cons (Q := Q) L p q f) ≪≫
      weakPrefixComparison (Q := Q) L zero unitor p (evaluate (Q := Q) L (q.cons f))
  let J : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (prescribedValue (Q := Q) L zero (p.comp (q.cons f)))
      (prescribedValue (Q := Q) L zero p ≫ prescribedValue (Q := Q) L zero (q.cons f)) := by
    change evaluate (Q := Q) L (p.comp (q.cons f)) ≅
      prescribedValue (Q := Q) L zero p ≫ evaluate (Q := Q) L (q.cons f)
    exact eqToIso (evaluate_comp_cons (Q := Q) L p q f) ≪≫
      weakPrefixComparison (Q := Q) L zero unitor p (evaluate (Q := Q) L (q.cons f))
  have hJ : HEq J R := by
    dsimp only [J, R]
    rfl
  have hReplacement :
      (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp
        (toLoc (Q := Q) p) (toLoc (Q := Q) (q.cons f)) =
      (Ia ≪≫ eqToIso eC).symm ≪≫ M ≪≫ whiskerRightIso (Ip ≪≫ V) u ≪≫
        whiskerLeftIso (prescribedValue (Q := Q) L zero p) (Iq ≪≫ eqToIso eG) := by
    change (valueComparison (Q := Q) L zero unitor (p.comp (q.cons f))).symm ≪≫ M ≪≫
      whiskerRightIso (valueComparison (Q := Q) L zero unitor p) u ≪≫
      whiskerLeftIso (prescribedValue (Q := Q) L zero p)
        (valueComparison (Q := Q) L zero unitor (q.cons f)) = _
    rw [valueComparison_eq_normalized (Q := Q) L zero unitor (p.comp (q.cons f)),
      valueComparison_eq_normalized (Q := Q) L zero unitor p,
      valueComparison_eq_normalized (Q := Q) L zero unitor (q.cons f), hConcatV, hSecondV]
    rfl
  have hInner : Ia.symm ≪≫ M ≪≫ whiskerRightIso (Ip ≪≫ V) u ≪≫
      whiskerLeftIso (prescribedValue (Q := Q) L zero p) Iq = R := by
    simpa only [R, V, Iso.trans_assoc, weakPrefixComparison_eq_normalized] using hNative
  let frame : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (evaluate (Q := Q) L (p.comp (q.cons f)))
      (prescribedValue (Q := Q) L zero p ≫ evaluate (Q := Q) L (q.cons f)) →
      @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (prescribedValue (Q := Q) L zero (p.comp (q.cons f)))
      (prescribedValue (Q := Q) L zero p ≫ prescribedValue (Q := Q) L zero (q.cons f)) :=
    fun I => (eqToIso eC).symm ≪≫ I ≪≫
      whiskerLeftIso (prescribedValue (Q := Q) L zero p) (eqToIso eG)
  let eT := congrArg
    (fun y : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj d) =>
      prescribedValue (Q := Q) L zero p ≫ y) eG
  have hFrame : frame R = J := by
    change (eqToIso eC).symm ≪≫ R ≪≫
      whiskerLeftIso (prescribedValue (Q := Q) L zero p) (eqToIso eG) = J
    rw [wholeWhiskerLeftEqToIso]
    exact frameNativeIso_of_fullHEq eC eT R J hJ
  exact hReplacement.trans
    ((frameNativePrescribedCompositor Ia M Ip V Iq eC eG).trans
      ((congrArg frame hInner).trans hFrame))

/-- The prescribed weak empty value leaves the complete two-generator compositor unchanged. -/
theorem prescribedPseudofunctor_mapComp_singletons {a b c : Q} (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) :
    (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp (toLoc (Q := Q) f.toPath) (toLoc (Q := Q) g.toPath) =
      (by
        have hConcatValue : prescribedValue (Q := Q) L zero ((f.toPath).comp (g.toPath)) = L.map f ≫ L.map g := by
          simp only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
            prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]
        have hSource : (prescribedPseudofunctor (Q := Q) L zero unitor).map
            (toLoc (Q := Q) (f.toPath) ≫ toLoc (Q := Q) (g.toPath)) = L.map f ≫ L.map g :=
          (congrArg
            (fun r : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver
                (locObj (Q := Q) a) (locObj (Q := Q) c) => (prescribedPseudofunctor (Q := Q) L zero unitor).map r)
            (toLoc_comp (Q := Q) (f.toPath) (g.toPath))).trans
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor ((f.toPath).comp (g.toPath))).trans hConcatValue)
        have hLeftValue : prescribedValue (Q := Q) L zero (f.toPath) = L.map f := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]
        have hRightValue : prescribedValue (Q := Q) L zero (g.toPath) = L.map g := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]
        have hTarget :
            (prescribedPseudofunctor (Q := Q) L zero unitor).map (toLoc (Q := Q) (f.toPath)) ≫
              (prescribedPseudofunctor (Q := Q) L zero unitor).map (toLoc (Q := Q) (g.toPath)) = L.map f ≫ L.map g :=
          congrArg₂
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
              fun r : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c) =>
                @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj b) (L.obj c) l r)
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor (f.toPath)).trans hLeftValue)
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor (g.toPath)).trans hRightValue)
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj c)) x y) hSource hTarget)
          (@Iso.refl (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
          (hB.homCategory (L.obj a) (L.obj c)) (L.map f ≫ L.map g))) := by
  let η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj c) := evaluate (Q := Q) L g.toPath
  let e := evaluate_comp_cons (Q := Q) L f.toPath (Path.nil : (@Quiver.Path Q hQ) b b) g
  have hx : evaluateAux (Q := Q) L f.toPath η = L.map f ≫ η := by
    simp only [Quiver.Hom.toPath, evaluateAux_cons, evaluateAux_nil]
  have hy : prescribedValue (Q := Q) L zero f.toPath ≫ η = L.map f ≫ η := by
    simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]
  have hWeak : weakPrefixComparison (Q := Q) L zero unitor f.toPath η = Eq.mpr
      (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
        @Iso _ (hB.homCategory (L.obj a) (L.obj c)) r t) hx hy) (Iso.refl (L.map f ≫ η)) :=
    weakPrefixComparison_singleton (Q := Q) L zero unitor f η
  have hStart : (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp
      (toLoc (Q := Q) f.toPath) (toLoc (Q := Q) g.toPath) =
      eqToIso e ≪≫ weakPrefixComparison (Q := Q) L zero unitor f.toPath η :=
    prescribedPseudofunctor_mapComp_cons (Q := Q) L zero unitor f.toPath Path.nil g
  have hWord := congrArg
    (fun I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c))
      (hB.homCategory (L.obj a) (L.obj c)) (evaluateAux (Q := Q) L f.toPath η)
      (prescribedValue (Q := Q) L zero f.toPath ≫ η) => eqToIso e ≪≫ I) hWeak
  have hz : L.map f ≫ η = L.map f ≫ L.map g :=
    congrArg (fun r => L.map f ≫ r) (evaluate_toPath (Q := Q) L g)
  exact hStart.trans (hWord.trans
    ((prependIsoEndpointTransport e hx hy (Iso.refl (L.map f ≫ η))).trans
      (iso_mpr_refl_nativeValue (e.trans hx) hy hz)))

/-- The three-generator right association leaves the singleton-pair compositor unchanged. -/
theorem prescribedPseudofunctor_mapComp_singleton_pair {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) (h : @Quiver.Hom Q hQ c d) :
    (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp (toLoc (Q := Q) f.toPath)
      (toLoc (Q := Q) (g.toPath.cons h)) =
      (by
        have hConcatValue : prescribedValue (Q := Q) L zero ((f.toPath).comp (g.toPath.cons h)) =
          L.map f ≫ (L.map g ≫ L.map h) := by
          simp only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
            prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]
        have hSource : (prescribedPseudofunctor (Q := Q) L zero unitor).map
            (toLoc (Q := Q) (f.toPath) ≫ toLoc (Q := Q) (g.toPath.cons h)) = L.map f ≫ (L.map g ≫ L.map h) :=
          (congrArg
            (fun r : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver
                (locObj (Q := Q) a) (locObj (Q := Q) d) => (prescribedPseudofunctor (Q := Q) L zero unitor).map r)
            (toLoc_comp (Q := Q) (f.toPath) (g.toPath.cons h))).trans
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor ((f.toPath).comp (g.toPath.cons h))).trans
              hConcatValue)
        have hLeftValue : prescribedValue (Q := Q) L zero (f.toPath) = L.map f := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]
        have hRightValue : prescribedValue (Q := Q) L zero (g.toPath.cons h) = L.map g ≫ L.map h := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]
        have hTarget :
            (prescribedPseudofunctor (Q := Q) L zero unitor).map (toLoc (Q := Q) (f.toPath)) ≫
              (prescribedPseudofunctor (Q := Q) L zero unitor).map (toLoc (Q := Q) (g.toPath.cons h)) =
                L.map f ≫ (L.map g ≫ L.map h) :=
          congrArg₂
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj b) =>
              fun r : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj d) =>
                @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj b) (L.obj d) l r)
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor (f.toPath)).trans hLeftValue)
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor (g.toPath.cons h)).trans hRightValue)
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj d)) x y) hSource hTarget)
          (@Iso.refl (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
          (hB.homCategory (L.obj a) (L.obj d)) (L.map f ≫ (L.map g ≫ L.map h)))) := by
  let η : @Quiver.Hom B hB.toQuiver (L.obj b) (L.obj d) := evaluate (Q := Q) L (g.toPath.cons h)
  let e := evaluate_comp_cons (Q := Q) L f.toPath g.toPath h
  have hx : evaluateAux (Q := Q) L f.toPath η = L.map f ≫ η := by
    simp only [Quiver.Hom.toPath, evaluateAux_cons, evaluateAux_nil]
  have hy : prescribedValue (Q := Q) L zero f.toPath ≫ η = L.map f ≫ η := by
    simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]
  have hWeak : weakPrefixComparison (Q := Q) L zero unitor f.toPath η = Eq.mpr
      (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
        @Iso _ (hB.homCategory (L.obj a) (L.obj d)) r t) hx hy) (Iso.refl (L.map f ≫ η)) :=
    weakPrefixComparison_singleton (Q := Q) L zero unitor f η
  have hStart : (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp
      (toLoc (Q := Q) f.toPath) (toLoc (Q := Q) (g.toPath.cons h)) =
      eqToIso e ≪≫ weakPrefixComparison (Q := Q) L zero unitor f.toPath η :=
    prescribedPseudofunctor_mapComp_cons (Q := Q) L zero unitor f.toPath g.toPath h
  have hWord := congrArg
    (fun I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d)) (evaluateAux (Q := Q) L f.toPath η)
      (prescribedValue (Q := Q) L zero f.toPath ≫ η) => eqToIso e ≪≫ I) hWeak
  have hz : L.map f ≫ η = L.map f ≫ (L.map g ≫ L.map h) :=
    congrArg (fun r => L.map f ≫ r) (evaluate_pair (Q := Q) L g h)
  exact hStart.trans (hWord.trans
    ((prependIsoEndpointTransport e hx hy (Iso.refl (L.map f ≫ η))).trans
      (iso_mpr_refl_nativeValue (e.trans hx) hy hz)))

/-- The prescribed value retains the same selected target inverse associator on a pair-singleton composition. -/
theorem prescribedPseudofunctor_mapComp_pair_singleton {a b c d : Q}
    (f : @Quiver.Hom Q hQ a b) (g : @Quiver.Hom Q hQ b c) (h : @Quiver.Hom Q hQ c d) :
    (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp (toLoc (Q := Q) (f.toPath.cons g))
      (toLoc (Q := Q) h.toPath) =
      (by
        have hConcatValue : prescribedValue (Q := Q) L zero ((f.toPath.cons g).comp (h.toPath)) =
          L.map f ≫ (L.map g ≫ L.map h) := by
          simp only [Quiver.Hom.toPath, Path.comp_cons, Path.comp_nil,
            prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]
        have hSource : (prescribedPseudofunctor (Q := Q) L zero unitor).map
            (toLoc (Q := Q) (f.toPath.cons g) ≫ toLoc (Q := Q) (h.toPath)) = L.map f ≫ (L.map g ≫ L.map h) :=
          (congrArg
            (fun r : @Quiver.Hom (LocallyDiscrete (Paths Q)) (@pathBicategory Q hQ).toQuiver
                (locObj (Q := Q) a) (locObj (Q := Q) d) => (prescribedPseudofunctor (Q := Q) L zero unitor).map r)
            (toLoc_comp (Q := Q) (f.toPath.cons g) (h.toPath))).trans
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor ((f.toPath.cons g).comp (h.toPath))).trans
              hConcatValue)
        have hLeftValue : prescribedValue (Q := Q) L zero (f.toPath.cons g) = L.map f ≫ L.map g := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]
        have hRightValue : prescribedValue (Q := Q) L zero (h.toPath) = L.map h := by
          simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_nil]
        have hTarget :
            (prescribedPseudofunctor (Q := Q) L zero unitor).map (toLoc (Q := Q) (f.toPath.cons g)) ≫
              (prescribedPseudofunctor (Q := Q) L zero unitor).map (toLoc (Q := Q) (h.toPath)) =
                (L.map f ≫ L.map g) ≫ L.map h :=
          congrArg₂
            (fun l : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj c) =>
              fun r : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d) =>
                @CategoryStruct.comp B hB.toCategoryStruct (L.obj a) (L.obj c) (L.obj d) l r)
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor (f.toPath.cons g)).trans hLeftValue)
            ((prescribedPseudofunctor_map (Q := Q) L zero unitor (h.toPath)).trans hRightValue)
        exact Eq.mpr
          (congrArg₂
            (fun x y : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
              @Iso _ (hB.homCategory (L.obj a) (L.obj d)) x y) hSource hTarget)
          ((@Bicategory.associator B hB (L.obj a) (L.obj b) (L.obj c) (L.obj d)
          (L.map f) (L.map g) (L.map h)).symm)) := by
  let η : @Quiver.Hom B hB.toQuiver (L.obj c) (L.obj d) := evaluate (Q := Q) L h.toPath
  let e := evaluate_comp_cons (Q := Q) L (f.toPath.cons g) (Path.nil : (@Quiver.Path Q hQ) c c) h
  let I : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (L.map f ≫ (L.map g ≫ η)) ((L.map f ≫ L.map g) ≫ η) :=
    (α_ (L.map f) (L.map g) η).symm
  let J : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d))
      (L.map f ≫ (L.map g ≫ L.map h)) ((L.map f ≫ L.map g) ≫ L.map h) :=
    (α_ (L.map f) (L.map g) (L.map h)).symm
  have hx : evaluateAux (Q := Q) L (f.toPath.cons g) η = L.map f ≫ (L.map g ≫ η) := by
    simp only [Quiver.Hom.toPath, evaluateAux_cons, evaluateAux_nil]
  have hy : prescribedValue (Q := Q) L zero (f.toPath.cons g) ≫ η = (L.map f ≫ L.map g) ≫ η := by
    simp only [Quiver.Hom.toPath, prescribedValue_cons, evaluateAux_cons, evaluateAux_nil]
  have hWeak : weakPrefixComparison (Q := Q) L zero unitor (f.toPath.cons g) η = Eq.mpr
      (congrArg₂ (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
        @Iso _ (hB.homCategory (L.obj a) (L.obj d)) r t) hx hy) I :=
    weakPrefixComparison_pair (Q := Q) L zero unitor f g η
  have hStart : (prescribedPseudofunctor (Q := Q) L zero unitor).mapComp
      (toLoc (Q := Q) (f.toPath.cons g)) (toLoc (Q := Q) h.toPath) =
      eqToIso e ≪≫ weakPrefixComparison (Q := Q) L zero unitor (f.toPath.cons g) η :=
    prescribedPseudofunctor_mapComp_cons (Q := Q) L zero unitor (f.toPath.cons g) Path.nil h
  have hWord := congrArg
    (fun K : @Iso (@Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d))
      (hB.homCategory (L.obj a) (L.obj d)) (evaluateAux (Q := Q) L (f.toPath.cons g) η)
      (prescribedValue (Q := Q) L zero (f.toPath.cons g) ≫ η) => eqToIso e ≪≫ K) hWeak
  have hη : η = L.map h := evaluate_toPath (Q := Q) L h
  have hfx : L.map f ≫ (L.map g ≫ η) = L.map f ≫ (L.map g ≫ L.map h) :=
    congrArg (fun r => L.map f ≫ (L.map g ≫ r)) hη
  have hfy : (L.map f ≫ L.map g) ≫ η = (L.map f ≫ L.map g) ≫ L.map h :=
    congrArg (fun r => (L.map f ≫ L.map g) ≫ r) hη
  have hNative : I = Eq.mpr (congrArg₂
      (fun r t : @Quiver.Hom B hB.toQuiver (L.obj a) (L.obj d) =>
        @Iso _ (hB.homCategory (L.obj a) (L.obj d)) r t) hfx hfy) J :=
    associator_symm_mpr_native (L.map f) (L.map g) hη
  exact hStart.trans (hWord.trans
    ((prependIsoEndpointTransport e hx hy I).trans
      (iso_mpr_nativeValue (e.trans hx) hy I hfx hfy J hNative)))

end CategoryTheory.Bicategory.PrescribedPathEvaluation

#print axioms CategoryTheory.Bicategory.PrescribedPathEvaluation.formalPseudofunctor
#print axioms CategoryTheory.Bicategory.PrescribedPathEvaluation.prescribedPseudofunctor
#print axioms CategoryTheory.Bicategory.PrescribedPathEvaluation.prescribedPseudofunctor_mapId
