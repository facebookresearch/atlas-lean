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

public import MathlibExt.CategoryTheory.Bicategory.Strictification.Evaluation

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The singleton pseudofunctor into the strict string bicategory

The specified singleton hom functors assemble into a pseudofunctor from the
original bicategory to its strict string bicategory. The identity constraint is
a genuine isomorphism from the singleton identity to the empty string; these
strings are not equal. The compositor is induced by the original associator
at the initial identity.

All five pseudofunctor coherence laws are proved for these chosen data. This
module does not construct a biadjoint comparison or global triangle modifications.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.StrictificationHom

open Quiver

universe w v u

variable {B : Type u} [instB : Bicategory.{w, v} B]

/-- The actual structural identity cap is the reflexive isomorphism.
This characterizes the completed native inclusion/lift data rather than
replacing it by an assumed identity comparison. -/
theorem structuralPathMapId_eq_refl (a : B) :
    structuralPathMapId a = Iso.refl (𝟙 a) := by
  apply Iso.ext
  have hNative :
      (structuralPathMapId a).hom = 𝟙 (𝟙 a) ≫ 𝟙 (𝟙 a) :=
    rfl
  change (structuralPathMapId a).hom = 𝟙 (𝟙 a)
  exact hNative.trans ((instB.homCategory a a).id_comp (𝟙 (𝟙 a)))

/-- The actual concatenation cap with a final singleton inserts precisely
the inverse left unitor in that second evaluation. The source word is still
the concatenated word, not an equality between unequal-length words. -/
theorem pathEvalConcatIso_singleton {a b c : B}
    (p : Path a b) (f : b ⟶ c) :
    pathEvalConcatIso p f.toPath =
      whiskerLeftIso (pathEval p) (λ_ f).symm := by
  apply Iso.ext
  have hNative :
      (pathEvalConcatIso p f.toPath).hom =
        ((ρ_ (pathEval p)).inv ▷ f ≫
          (α_ (pathEval p) (𝟙 b) f).hom) ≫
          𝟙 (pathEval p ≫ (𝟙 b ≫ f)) :=
    rfl
  change (pathEvalConcatIso p f.toPath).hom = pathEval p ◁ (λ_ f).inv
  exact hNative.trans
    (((instB.homCategory a c).comp_id
      ((ρ_ (pathEval p)).inv ▷ f ≫
        (α_ (pathEval p) (𝟙 b) f).hom)).trans
      (Bicategory.triangle_assoc_comp_right_inv (pathEval p) f))

/-- The actual identity comparison from the singleton identity to the empty word. -/
def singletonMapId (a : B) :
    @Iso (HomCategory a a) (inferInstance : Category.{w} (HomCategory a a))
      (𝟙 a).toPath Path.nil :=
  (emptyIdentityIso a).symm

/-- The actual compositor from a singleton composite to the two-letter word.
Its evaluated hom is the inverse original associator at the initial identity. -/
def singletonMapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    @Iso (HomCategory a c) (inferInstance : Category.{w} (HomCategory a c))
      (f ≫ g).toPath (f.toPath.comp g.toPath) :=
  InducedCategory.isoMk (D := (a ⟶ c))
    (F := pathEval (B := B) (a := a) (b := c))
    (X := (f ≫ g).toPath) (Y := f.toPath.comp g.toPath)
    ((α_ (𝟙 a) f g).symm)

/-- Genuine left-whisker compatibility of the specified singleton action. -/
theorem singleton_whisker_left (a b c : B) (f : a ⟶ b)
    {g h : b ⟶ c} (η : g ⟶ h) :
    (singletonFunctor a c).map (f ◁ η) =
      (singletonMapComp f g).hom ≫
        (concatWhiskerLeftFunctor a b c f.toPath).map
          ((singletonFunctor b c).map η) ≫
        (singletonMapComp f h).inv := by
  have hCapG :
      pathEvalConcatIso (f.toPath : HomCategory a b)
          ((singletonFunctor b c).obj g : HomCategory b c) =
        whiskerLeftIso (𝟙 a ≫ f) (λ_ g).symm :=
    @pathEvalConcatIso_singleton B instB a b c f.toPath g
  have hCapH :
      pathEvalConcatIso (f.toPath : HomCategory a b)
          ((singletonFunctor b c).obj h : HomCategory b c) =
        whiskerLeftIso (𝟙 a ≫ f) (λ_ h).symm :=
    @pathEvalConcatIso_singleton B instB a b c f.toPath h
  have hG := congrArg
    (fun e : (𝟙 a ≫ f) ≫ g ≅ (𝟙 a ≫ f) ≫ (𝟙 b ≫ g) => e.hom) hCapG
  have hH := congrArg
    (fun e : (𝟙 a ≫ f) ≫ h ≅ (𝟙 a ≫ f) ≫ (𝟙 b ≫ h) => e.inv) hCapH
  change
    (pathEvalConcatIso f.toPath ((singletonFunctor b c).obj g)).hom =
      (𝟙 a ≫ f) ◁ (λ_ g).inv at hG
  change
    (pathEvalConcatIso f.toPath ((singletonFunctor b c).obj h)).inv =
      (𝟙 a ≫ f) ◁ (λ_ h).hom at hH
  apply InducedCategory.hom_ext (D := (a ⟶ c))
    (F := @pathEval B instB a c)
  change
    𝟙 a ◁ (f ◁ η) =
      (α_ (𝟙 a) f g).inv ≫
        (evaluationFunctor a c).map
          ((concatWhiskerLeftFunctor a b c f.toPath).map
            ((singletonFunctor b c).map η)) ≫
        (α_ (𝟙 a) f h).hom
  rw [evaluation_whisker_left, hG, hH]
  change
    𝟙 a ◁ (f ◁ η) =
      (α_ (𝟙 a) f g).inv ≫
        (((𝟙 a ≫ f) ◁ (λ_ g).inv ≫
          (𝟙 a ≫ f) ◁ (𝟙 b ◁ η) ≫
          (𝟙 a ≫ f) ◁ (λ_ h).hom) ≫
          (α_ (𝟙 a) f h).hom)
  let jf : a ⟶ b := 𝟙 a ≫ f
  have hUnit : η = (λ_ g).inv ≫ (𝟙 b ◁ η) ≫ (λ_ h).hom :=
    Bicategory.id_whiskerLeft_symm η
  have hExpand :
      jf ◁ η =
        jf ◁ (λ_ g).inv ≫ jf ◁ (𝟙 b ◁ η) ≫ jf ◁ (λ_ h).hom := by
    calc
      jf ◁ η = jf ◁ ((λ_ g).inv ≫ (𝟙 b ◁ η) ≫ (λ_ h).hom) :=
        congrArg (fun z : g ⟶ h => jf ◁ z) hUnit
      _ = jf ◁ (λ_ g).inv ≫ jf ◁ (𝟙 b ◁ η) ≫ jf ◁ (λ_ h).hom :=
        (Bicategory.whiskerLeft_comp jf (λ_ g).inv
          ((𝟙 b ◁ η) ≫ (λ_ h).hom)).trans
          (congrArg
            (fun z : jf ≫ (𝟙 b ≫ g) ⟶ jf ≫ h => jf ◁ (λ_ g).inv ≫ z)
            (Bicategory.whiskerLeft_comp jf (𝟙 b ◁ η) (λ_ h).hom))
  exact (Bicategory.comp_whiskerLeft_symm (𝟙 a) f η).trans
    (congrArg
      (fun z : jf ≫ g ⟶ jf ≫ h =>
        (α_ (𝟙 a) f g).inv ≫ z ≫ (α_ (𝟙 a) f h).hom)
      hExpand)

/-- Genuine right-whisker compatibility, with the actual fixed-cell exchange. -/
theorem singleton_whisker_right (a b c : B)
    {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    (singletonFunctor a c).map (η ▷ g) =
      (singletonMapComp f g).hom ≫
        (concatWhiskerRightFunctor a b c g.toPath).map
          ((singletonFunctor a b).map η) ≫
        (singletonMapComp f' g).inv := by
  have hCapF :
      pathEvalConcatIso ((singletonFunctor a b).obj f : HomCategory a b)
          (g.toPath : HomCategory b c) =
        whiskerLeftIso (𝟙 a ≫ f) (λ_ g).symm :=
    @pathEvalConcatIso_singleton B instB a b c ((singletonFunctor a b).obj f) g
  have hCapF' :
      pathEvalConcatIso ((singletonFunctor a b).obj f' : HomCategory a b)
          (g.toPath : HomCategory b c) =
        whiskerLeftIso (𝟙 a ≫ f') (λ_ g).symm :=
    @pathEvalConcatIso_singleton B instB a b c ((singletonFunctor a b).obj f') g
  have hF := congrArg
    (fun e : (𝟙 a ≫ f) ≫ g ≅ (𝟙 a ≫ f) ≫ (𝟙 b ≫ g) => e.hom) hCapF
  have hF' := congrArg
    (fun e : (𝟙 a ≫ f') ≫ g ≅ (𝟙 a ≫ f') ≫ (𝟙 b ≫ g) => e.inv) hCapF'
  change
    (pathEvalConcatIso ((singletonFunctor a b).obj f) g.toPath).hom =
      (𝟙 a ≫ f) ◁ (λ_ g).inv at hF
  change
    (pathEvalConcatIso ((singletonFunctor a b).obj f') g.toPath).inv =
      (𝟙 a ≫ f') ◁ (λ_ g).hom at hF'
  apply InducedCategory.hom_ext (D := (a ⟶ c))
    (F := @pathEval B instB a c)
  change
    𝟙 a ◁ (η ▷ g) =
      (α_ (𝟙 a) f g).inv ≫
        (evaluationFunctor a c).map
          ((concatWhiskerRightFunctor a b c g.toPath).map
            ((singletonFunctor a b).map η)) ≫
        (α_ (𝟙 a) f' g).hom
  rw [evaluation_whisker_right, hF, hF']
  let jf : a ⟶ b := 𝟙 a ≫ f
  let jf' : a ⟶ b := 𝟙 a ≫ f'
  let iη : jf ⟶ jf' := 𝟙 a ◁ η
  change
    𝟙 a ◁ (η ▷ g) =
      (α_ (𝟙 a) f g).inv ≫
        ((jf ◁ (λ_ g).inv ≫ iη ▷ (𝟙 b ≫ g) ≫ jf' ◁ (λ_ g).hom) ≫
          (α_ (𝟙 a) f' g).hom)
  have hExchange :
      jf ◁ (λ_ g).inv ≫ iη ▷ (𝟙 b ≫ g) =
        iη ▷ g ≫ jf' ◁ (λ_ g).inv :=
    Bicategory.whisker_exchange iη (λ_ g).inv
  have hCancel :
      jf' ◁ (λ_ g).inv ≫ jf' ◁ (λ_ g).hom = 𝟙 (jf' ≫ g) :=
    Bicategory.whiskerLeft_inv_hom jf' (λ_ g)
  have hMiddle :
      jf ◁ (λ_ g).inv ≫ iη ▷ (𝟙 b ≫ g) ≫ jf' ◁ (λ_ g).hom =
        iη ▷ g := by
    calc
      jf ◁ (λ_ g).inv ≫ iη ▷ (𝟙 b ≫ g) ≫ jf' ◁ (λ_ g).hom =
          (jf ◁ (λ_ g).inv ≫ iη ▷ (𝟙 b ≫ g)) ≫ jf' ◁ (λ_ g).hom :=
        ((instB.homCategory a c).assoc
          (jf ◁ (λ_ g).inv) (iη ▷ (𝟙 b ≫ g)) (jf' ◁ (λ_ g).hom)).symm
      _ = (iη ▷ g ≫ jf' ◁ (λ_ g).inv) ≫ jf' ◁ (λ_ g).hom :=
        congrArg
          (fun z : jf ≫ g ⟶ jf' ≫ (𝟙 b ≫ g) => z ≫ jf' ◁ (λ_ g).hom)
          hExchange
      _ = iη ▷ g ≫ (jf' ◁ (λ_ g).inv ≫ jf' ◁ (λ_ g).hom) :=
        (instB.homCategory a c).assoc
          (iη ▷ g) (jf' ◁ (λ_ g).inv) (jf' ◁ (λ_ g).hom)
      _ = iη ▷ g ≫ 𝟙 (jf' ≫ g) :=
        congrArg (fun z : jf' ≫ g ⟶ jf' ≫ g => (iη ▷ g) ≫ z) hCancel
      _ = iη ▷ g := (instB.homCategory a c).comp_id (iη ▷ g)
  exact (Bicategory.whisker_assoc_symm (𝟙 a) η g).trans
    (congrArg
      (fun z : jf ≫ g ⟶ jf' ≫ g =>
        (α_ (𝟙 a) f g).inv ≫ z ≫ (α_ (𝟙 a) f' g).hom)
      hMiddle.symm)

/-- The actual associator constraint, reflected through faithful evaluation.
The intermediate evaluation caps cancel as their actual inverse/hom pairs. -/
theorem singleton_associator (a b c d : B)
    (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (singletonFunctor a d).map (α_ f g h).hom =
      (singletonMapComp (f ≫ g) h).hom ≫
        (concatWhiskerRightFunctor a c d h.toPath).map
          (singletonMapComp f g).hom ≫
        ((concatAssociatorNatIso a b c d).app
          (f.toPath, (g.toPath, h.toPath))).hom ≫
        (concatWhiskerLeftFunctor a b d f.toPath).map
          (singletonMapComp g h).inv ≫
        (singletonMapComp f (g ≫ h)).inv := by
  have hR :
      (evaluationFunctor a d).map
          ((concatWhiskerRightFunctor a c d h.toPath).map
            (singletonMapComp f g).hom) =
        (pathEvalConcatIso (f ≫ g).toPath h.toPath).hom ≫
          (α_ (𝟙 a) f g).inv ▷ pathEval h.toPath ≫
          (pathEvalConcatIso (f.toPath.comp g.toPath) h.toPath).inv := by
    have h0 := @evaluation_whisker_right B instB a c d
      (f ≫ g).toPath (f.toPath.comp g.toPath) (singletonMapComp f g).hom h.toPath
    change
      (evaluationFunctor a d).map
          ((concatWhiskerRightFunctor a c d h.toPath).map
            (singletonMapComp f g).hom) =
        (pathEvalConcatIso (f ≫ g).toPath h.toPath).hom ≫
          (α_ (𝟙 a) f g).inv ▷ pathEval h.toPath ≫
          (pathEvalConcatIso (f.toPath.comp g.toPath) h.toPath).inv at h0
    exact h0
  have hA :
      (evaluationFunctor a d).map
          (((concatAssociatorNatIso a b c d).app
            (f.toPath, (g.toPath, h.toPath))).hom) =
        (pathEvalConcatIso (f.toPath.comp g.toPath) h.toPath).hom ≫
          (pathEvalConcatIso f.toPath g.toPath).hom ▷ pathEval h.toPath ≫
          (α_ (pathEval f.toPath) (pathEval g.toPath) (pathEval h.toPath)).hom ≫
          pathEval f.toPath ◁ (pathEvalConcatIso g.toPath h.toPath).inv ≫
          (pathEvalConcatIso f.toPath (g.toPath.comp h.toPath)).inv :=
    @evaluation_associator B instB a b c d f.toPath g.toPath h.toPath
  have hL :
      (evaluationFunctor a d).map
          ((concatWhiskerLeftFunctor a b d f.toPath).map
            (singletonMapComp g h).inv) =
        (pathEvalConcatIso f.toPath (g.toPath.comp h.toPath)).hom ≫
          pathEval f.toPath ◁ (α_ (𝟙 b) g h).hom ≫
          (pathEvalConcatIso f.toPath (g ≫ h).toPath).inv := by
    have h0 := @evaluation_whisker_left B instB a b d f.toPath
      (g.toPath.comp h.toPath) (g ≫ h).toPath (singletonMapComp g h).inv
    change
      (evaluationFunctor a d).map
          ((concatWhiskerLeftFunctor a b d f.toPath).map
            (singletonMapComp g h).inv) =
        (pathEvalConcatIso f.toPath (g.toPath.comp h.toPath)).hom ≫
          pathEval f.toPath ◁ (α_ (𝟙 b) g h).hom ≫
          (pathEvalConcatIso f.toPath (g ≫ h).toPath).inv at h0
    exact h0
  let ef : a ⟶ b := 𝟙 a ≫ f
  let eg : b ⟶ c := 𝟙 b ≫ g
  let eh : c ⟶ d := 𝟙 c ≫ h
  let beforeR : a ⟶ d := (𝟙 a ≫ (f ≫ g)) ≫ h
  let middle : a ⟶ d := (ef ≫ g) ≫ h
  let afterL : a ⟶ d := ef ≫ (g ≫ h)
  let start : a ⟶ d := 𝟙 a ≫ ((f ≫ g) ≫ h)
  let finish : a ⟶ d := 𝟙 a ≫ (f ≫ (g ≫ h))
  let capR : beforeR ≅ (𝟙 a ≫ (f ≫ g)) ≫ eh :=
    pathEvalConcatIso (f ≫ g).toPath h.toPath
  let capLeft : middle ≅ (ef ≫ g) ≫ eh :=
    pathEvalConcatIso (f.toPath.comp g.toPath) h.toPath
  let capFG : ef ≫ g ≅ ef ≫ eg :=
    pathEvalConcatIso f.toPath g.toPath
  let capGH : eg ≫ h ≅ eg ≫ eh :=
    pathEvalConcatIso g.toPath h.toPath
  let capRight : middle ≅ ef ≫ (eg ≫ h) :=
    pathEvalConcatIso f.toPath (g.toPath.comp h.toPath)
  let capL : afterL ≅ ef ≫ (𝟙 b ≫ (g ≫ h)) :=
    pathEvalConcatIso f.toPath (g ≫ h).toPath
  let r : beforeR ⟶ middle :=
    (evaluationFunctor a d).map
      ((concatWhiskerRightFunctor a c d h.toPath).map
        (singletonMapComp f g).hom)
  let s : middle ⟶ middle :=
    (evaluationFunctor a d).map
      (((concatAssociatorNatIso a b c d).app
        (f.toPath, (g.toPath, h.toPath))).hom)
  let l : middle ⟶ afterL :=
    (evaluationFunctor a d).map
      ((concatWhiskerLeftFunctor a b d f.toPath).map
        (singletonMapComp g h).inv)
  let rExpansion : beforeR ⟶ middle :=
    capR.hom ≫ (α_ (𝟙 a) f g).inv ▷ eh ≫ capLeft.inv
  let aExpansion : middle ⟶ middle :=
    capLeft.hom ≫ capFG.hom ▷ eh ≫ (α_ ef eg eh).hom ≫
      ef ◁ capGH.inv ≫ capRight.inv
  let lExpansion : middle ⟶ afterL :=
    capRight.hom ≫ ef ◁ (α_ (𝟙 b) g h).hom ≫ capL.inv
  have eR : r = rExpansion := hR
  have eA : s = aExpansion := hA
  have eL : l = lExpansion := hL
  have hWhole :
      (α_ (𝟙 a) (f ≫ g) h).inv ≫ r ≫ s ≫ l ≫
          (α_ (𝟙 a) f (g ≫ h)).hom =
        (α_ (𝟙 a) (f ≫ g) h).inv ≫ rExpansion ≫ aExpansion ≫
          lExpansion ≫ (α_ (𝟙 a) f (g ≫ h)).hom :=
    (congrArg
      (fun z : beforeR ⟶ middle =>
        (α_ (𝟙 a) (f ≫ g) h).inv ≫ z ≫ s ≫ l ≫
          (α_ (𝟙 a) f (g ≫ h)).hom) eR).trans
      ((congrArg
        (fun z : middle ⟶ middle =>
          (α_ (𝟙 a) (f ≫ g) h).inv ≫ rExpansion ≫ z ≫ l ≫
            (α_ (𝟙 a) f (g ≫ h)).hom) eA).trans
        (congrArg
          (fun z : middle ⟶ afterL =>
            (α_ (𝟙 a) (f ≫ g) h).inv ≫ rExpansion ≫ aExpansion ≫ z ≫
              (α_ (𝟙 a) f (g ≫ h)).hom) eL))
  let K (tR : beforeR ⟶ (𝟙 a ≫ (f ≫ g)) ≫ eh)
      (tFG : ef ≫ g ⟶ ef ≫ eg)
      (tGH : eg ≫ eh ⟶ eg ≫ h)
      (tL : ef ≫ (𝟙 b ≫ (g ≫ h)) ⟶ afterL) : start ⟶ finish :=
    (α_ (𝟙 a) (f ≫ g) h).inv ≫ tR ≫
      (α_ (𝟙 a) f g).inv ▷ eh ≫ tFG ▷ eh ≫ (α_ ef eg eh).hom ≫
      ef ◁ tGH ≫ ef ◁ (α_ (𝟙 b) g h).hom ≫ tL ≫
      (α_ (𝟙 a) f (g ≫ h)).hom
  have hCancel :
      ∀ (cR : beforeR ≅ (𝟙 a ≫ (f ≫ g)) ≫ eh)
        (cLeft : middle ≅ (ef ≫ g) ≫ eh)
        (cFG : ef ≫ g ≅ ef ≫ eg)
        (cGH : eg ≫ h ≅ eg ≫ eh)
        (cRight : middle ≅ ef ≫ (eg ≫ h))
        (cL : afterL ≅ ef ≫ (𝟙 b ≫ (g ≫ h))),
        (α_ (𝟙 a) (f ≫ g) h).inv ≫
            (cR.hom ≫ (α_ (𝟙 a) f g).inv ▷ eh ≫ cLeft.inv) ≫
            (cLeft.hom ≫ cFG.hom ▷ eh ≫ (α_ ef eg eh).hom ≫
              ef ◁ cGH.inv ≫ cRight.inv) ≫
            (cRight.hom ≫ ef ◁ (α_ (𝟙 b) g h).hom ≫ cL.inv) ≫
            (α_ (𝟙 a) f (g ≫ h)).hom =
          K cR.hom cFG.hom cGH.inv cL.inv := by
    intro cR cLeft cFG cGH cRight cL
    dsimp only [K]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hCanceled :
      (α_ (𝟙 a) (f ≫ g) h).inv ≫ rExpansion ≫ aExpansion ≫
          lExpansion ≫ (α_ (𝟙 a) f (g ≫ h)).hom =
        K capR.hom capFG.hom capGH.inv capL.inv :=
    hCancel capR capLeft capFG capGH capRight capL
  have hCapR : capR = whiskerLeftIso (𝟙 a ≫ (f ≫ g)) (λ_ h).symm :=
    @pathEvalConcatIso_singleton B instB a c d (f ≫ g).toPath h
  have hCapFG : capFG = whiskerLeftIso ef (λ_ g).symm :=
    @pathEvalConcatIso_singleton B instB a b c f.toPath g
  have hCapGH : capGH = whiskerLeftIso eg (λ_ h).symm :=
    @pathEvalConcatIso_singleton B instB b c d g.toPath h
  have hCapL : capL = whiskerLeftIso ef (λ_ (g ≫ h)).symm :=
    @pathEvalConcatIso_singleton B instB a b d f.toPath (g ≫ h)
  have eCapR : capR.hom = (𝟙 a ≫ (f ≫ g)) ◁ (λ_ h).inv :=
    congrArg (fun z : beforeR ≅ (𝟙 a ≫ (f ≫ g)) ≫ eh => z.hom) hCapR
  have eCapFG : capFG.hom = ef ◁ (λ_ g).inv :=
    congrArg (fun z : ef ≫ g ≅ ef ≫ eg => z.hom) hCapFG
  have eCapGH : capGH.inv = eg ◁ (λ_ h).hom :=
    congrArg (fun z : eg ≫ h ≅ eg ≫ eh => z.inv) hCapGH
  have eCapL : capL.inv = ef ◁ (λ_ (g ≫ h)).hom :=
    congrArg (fun z : afterL ≅ ef ≫ (𝟙 b ≫ (g ≫ h)) => z.inv) hCapL
  have hSelected :
      K capR.hom capFG.hom capGH.inv capL.inv =
        K ((𝟙 a ≫ (f ≫ g)) ◁ (λ_ h).inv) (ef ◁ (λ_ g).inv)
          (eg ◁ (λ_ h).hom) (ef ◁ (λ_ (g ≫ h)).hom) :=
    (congrArg
      (fun z : beforeR ⟶ (𝟙 a ≫ (f ≫ g)) ≫ eh =>
        K z capFG.hom capGH.inv capL.inv) eCapR).trans
      ((congrArg
        (fun z : ef ≫ g ⟶ ef ≫ eg =>
          K ((𝟙 a ≫ (f ≫ g)) ◁ (λ_ h).inv) z capGH.inv capL.inv)
        eCapFG).trans
        ((congrArg
          (fun z : eg ≫ eh ⟶ eg ≫ h =>
            K ((𝟙 a ≫ (f ≫ g)) ◁ (λ_ h).inv) (ef ◁ (λ_ g).inv) z capL.inv)
          eCapGH).trans
          (congrArg
            (fun z : ef ≫ (𝟙 b ≫ (g ≫ h)) ⟶ afterL =>
              K ((𝟙 a ≫ (f ≫ g)) ◁ (λ_ h).inv) (ef ◁ (λ_ g).inv)
                (eg ◁ (λ_ h).hom) z) eCapL)))
  have hNative :
      𝟙 a ◁ (α_ f g h).hom =
        K ((𝟙 a ≫ (f ≫ g)) ◁ (λ_ h).inv) (ef ◁ (λ_ g).inv)
          (eg ◁ (λ_ h).hom) (ef ◁ (λ_ (g ≫ h)).hom) := by
    dsimp only [K, ef, eg, eh, beforeR, middle, afterL, start, finish]
    bicategory
  apply InducedCategory.hom_ext (D := (a ⟶ d))
    (F := @pathEval B instB a d)
  change
    𝟙 a ◁ (α_ f g h).hom =
      (α_ (𝟙 a) (f ≫ g) h).inv ≫
        (evaluationFunctor a d).map
          ((concatWhiskerRightFunctor a c d h.toPath).map
            (singletonMapComp f g).hom) ≫
        (evaluationFunctor a d).map
          (((concatAssociatorNatIso a b c d).app
            (f.toPath, (g.toPath, h.toPath))).hom) ≫
        (evaluationFunctor a d).map
          ((concatWhiskerLeftFunctor a b d f.toPath).map
            (singletonMapComp g h).inv) ≫
        (α_ (𝟙 a) f (g ≫ h)).hom
  exact hNative.trans (hWhole.trans (hCanceled.trans hSelected)).symm

/-- The actual left-unit constraint, retaining the singleton-to-empty cap. -/
theorem singleton_left_unitor (a b : B) (f : a ⟶ b) :
    (singletonFunctor a b).map (λ_ f).hom =
      (singletonMapComp (𝟙 a) f).hom ≫
        (concatWhiskerRightFunctor a a b f.toPath).map (singletonMapId a).hom ≫
        ((concatLeftUnitorNatIso a b).app f.toPath).hom := by
  have hR :
      (evaluationFunctor a b).map
          ((concatWhiskerRightFunctor a a b f.toPath).map
            (singletonMapId a).hom) =
        (pathEvalConcatIso (𝟙 a).toPath f.toPath).hom ≫
          (λ_ (𝟙 a)).hom ▷ pathEval f.toPath ≫
          (pathEvalConcatIso (Path.nil : HomCategory a a) f.toPath).inv := by
    have h0 := @evaluation_whisker_right B instB a a b
      (𝟙 a).toPath (Path.nil : HomCategory a a) (singletonMapId a).hom f.toPath
    change
      (evaluationFunctor a b).map
          ((concatWhiskerRightFunctor a a b f.toPath).map
            (singletonMapId a).hom) =
        (pathEvalConcatIso (𝟙 a).toPath f.toPath).hom ≫
          (λ_ (𝟙 a)).hom ▷ pathEval f.toPath ≫
          (pathEvalConcatIso (Path.nil : HomCategory a a) f.toPath).inv at h0
    exact h0
  have hU :
      (evaluationFunctor a b).map
          (((concatLeftUnitorNatIso a b).app f.toPath).hom) =
        (pathEvalConcatIso (Path.nil : HomCategory a a) f.toPath).hom ≫
          (structuralPathMapId a).hom ▷ pathEval f.toPath ≫
          (λ_ (pathEval f.toPath)).hom :=
    @evaluation_left_unitor B instB a b f.toPath
  let ef : a ⟶ b := 𝟙 a ≫ f
  let middle : a ⟶ b := (𝟙 a ≫ 𝟙 a) ≫ f
  let start : a ⟶ b := 𝟙 a ≫ (𝟙 a ≫ f)
  let capSingle : middle ≅ (𝟙 a ≫ 𝟙 a) ≫ ef :=
    pathEvalConcatIso (𝟙 a).toPath f.toPath
  let capNil : ef ≅ 𝟙 a ≫ ef :=
    pathEvalConcatIso (Path.nil : HomCategory a a) f.toPath
  let identityCap : (𝟙 a : a ⟶ a) ≅ (𝟙 a : a ⟶ a) :=
    structuralPathMapId a
  let r : middle ⟶ ef :=
    (evaluationFunctor a b).map
      ((concatWhiskerRightFunctor a a b f.toPath).map (singletonMapId a).hom)
  let u : ef ⟶ ef :=
    (evaluationFunctor a b).map (((concatLeftUnitorNatIso a b).app f.toPath).hom)
  let rExpansion : middle ⟶ ef :=
    capSingle.hom ≫ (λ_ (𝟙 a)).hom ▷ ef ≫ capNil.inv
  let uExpansion : ef ⟶ ef :=
    capNil.hom ≫ identityCap.hom ▷ ef ≫ (λ_ ef).hom
  have eR : r = rExpansion := hR
  have eU : u = uExpansion := hU
  have hWhole :
      (α_ (𝟙 a) (𝟙 a) f).inv ≫ r ≫ u =
        (α_ (𝟙 a) (𝟙 a) f).inv ≫ rExpansion ≫ uExpansion :=
    (congrArg
      (fun z : middle ⟶ ef => (α_ (𝟙 a) (𝟙 a) f).inv ≫ z ≫ u) eR).trans
      (congrArg
        (fun z : ef ⟶ ef => (α_ (𝟙 a) (𝟙 a) f).inv ≫ rExpansion ≫ z) eU)
  let K (t : middle ⟶ (𝟙 a ≫ 𝟙 a) ≫ ef)
      (i : (𝟙 a : a ⟶ a) ⟶ (𝟙 a : a ⟶ a)) : start ⟶ ef :=
    (α_ (𝟙 a) (𝟙 a) f).inv ≫ t ≫
      (λ_ (𝟙 a)).hom ▷ ef ≫ i ▷ ef ≫ (λ_ ef).hom
  have hCancel :
      ∀ (cSingle : middle ≅ (𝟙 a ≫ 𝟙 a) ≫ ef)
        (cNil : ef ≅ 𝟙 a ≫ ef)
        (i : (𝟙 a : a ⟶ a) ≅ (𝟙 a : a ⟶ a)),
        (α_ (𝟙 a) (𝟙 a) f).inv ≫
            (cSingle.hom ≫ (λ_ (𝟙 a)).hom ▷ ef ≫ cNil.inv) ≫
            (cNil.hom ≫ i.hom ▷ ef ≫ (λ_ ef).hom) =
          K cSingle.hom i.hom := by
    intro cSingle cNil i
    dsimp only [K]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hCanceled :
      (α_ (𝟙 a) (𝟙 a) f).inv ≫ rExpansion ≫ uExpansion =
        K capSingle.hom identityCap.hom :=
    hCancel capSingle capNil identityCap
  have hCapSingle :
      capSingle = whiskerLeftIso (𝟙 a ≫ 𝟙 a) (λ_ f).symm :=
    @pathEvalConcatIso_singleton B instB a a b (𝟙 a).toPath f
  have hIdentityCap : identityCap = Iso.refl (𝟙 a) :=
    structuralPathMapId_eq_refl a
  have eCapSingle : capSingle.hom = (𝟙 a ≫ 𝟙 a) ◁ (λ_ f).inv :=
    congrArg (fun z : middle ≅ (𝟙 a ≫ 𝟙 a) ≫ ef => z.hom) hCapSingle
  have eIdentityCap : identityCap.hom = 𝟙 (𝟙 a : a ⟶ a) :=
    congrArg
      (fun z : (𝟙 a : a ⟶ a) ≅ (𝟙 a : a ⟶ a) => z.hom) hIdentityCap
  have hSelected :
      K capSingle.hom identityCap.hom =
        K ((𝟙 a ≫ 𝟙 a) ◁ (λ_ f).inv) (𝟙 (𝟙 a : a ⟶ a)) :=
    (congrArg
      (fun z : middle ⟶ (𝟙 a ≫ 𝟙 a) ≫ ef => K z identityCap.hom)
      eCapSingle).trans
      (congrArg
        (fun z : (𝟙 a : a ⟶ a) ⟶ (𝟙 a : a ⟶ a) =>
          K ((𝟙 a ≫ 𝟙 a) ◁ (λ_ f).inv) z) eIdentityCap)
  have hNative :
      𝟙 a ◁ (λ_ f).hom =
        K ((𝟙 a ≫ 𝟙 a) ◁ (λ_ f).inv) (𝟙 (𝟙 a : a ⟶ a)) := by
    dsimp only [K, ef, middle, start]
    bicategory
  apply InducedCategory.hom_ext (D := (a ⟶ b))
    (F := @pathEval B instB a b)
  change
    𝟙 a ◁ (λ_ f).hom =
      (α_ (𝟙 a) (𝟙 a) f).inv ≫
        (evaluationFunctor a b).map
          ((concatWhiskerRightFunctor a a b f.toPath).map
            (singletonMapId a).hom) ≫
        (evaluationFunctor a b).map
          (((concatLeftUnitorNatIso a b).app f.toPath).hom)
  exact hNative.trans (hWhole.trans (hCanceled.trans hSelected)).symm

/-- The actual right-unit constraint with the same chosen empty-word cap. -/
theorem singleton_right_unitor (a b : B) (f : a ⟶ b) :
    (singletonFunctor a b).map (ρ_ f).hom =
      (singletonMapComp f (𝟙 b)).hom ≫
        (concatWhiskerLeftFunctor a b b f.toPath).map (singletonMapId b).hom ≫
        ((concatRightUnitorNatIso a b).app f.toPath).hom := by
  have hL :
      (evaluationFunctor a b).map
          ((concatWhiskerLeftFunctor a b b f.toPath).map
            (singletonMapId b).hom) =
        (pathEvalConcatIso f.toPath (𝟙 b).toPath).hom ≫
          pathEval f.toPath ◁ (λ_ (𝟙 b)).hom ≫
          (pathEvalConcatIso f.toPath (Path.nil : HomCategory b b)).inv := by
    have h0 := @evaluation_whisker_left B instB a b b f.toPath
      (𝟙 b).toPath (Path.nil : HomCategory b b) (singletonMapId b).hom
    change
      (evaluationFunctor a b).map
          ((concatWhiskerLeftFunctor a b b f.toPath).map
            (singletonMapId b).hom) =
        (pathEvalConcatIso f.toPath (𝟙 b).toPath).hom ≫
          pathEval f.toPath ◁ (λ_ (𝟙 b)).hom ≫
          (pathEvalConcatIso f.toPath (Path.nil : HomCategory b b)).inv at h0
    exact h0
  have hU :
      (evaluationFunctor a b).map
          (((concatRightUnitorNatIso a b).app f.toPath).hom) =
        (pathEvalConcatIso f.toPath (Path.nil : HomCategory b b)).hom ≫
          pathEval f.toPath ◁ (structuralPathMapId b).hom ≫
          (ρ_ (pathEval f.toPath)).hom :=
    @evaluation_right_unitor B instB a b f.toPath
  let ef : a ⟶ b := 𝟙 a ≫ f
  let middle : a ⟶ b := ef ≫ 𝟙 b
  let start : a ⟶ b := 𝟙 a ≫ (f ≫ 𝟙 b)
  let capSingle : middle ≅ ef ≫ (𝟙 b ≫ 𝟙 b) :=
    pathEvalConcatIso f.toPath (𝟙 b).toPath
  let capNil : ef ≅ ef ≫ 𝟙 b :=
    pathEvalConcatIso f.toPath (Path.nil : HomCategory b b)
  let identityCap : (𝟙 b : b ⟶ b) ≅ (𝟙 b : b ⟶ b) :=
    structuralPathMapId b
  let l : middle ⟶ ef :=
    (evaluationFunctor a b).map
      ((concatWhiskerLeftFunctor a b b f.toPath).map (singletonMapId b).hom)
  let u : ef ⟶ ef :=
    (evaluationFunctor a b).map (((concatRightUnitorNatIso a b).app f.toPath).hom)
  let lExpansion : middle ⟶ ef :=
    capSingle.hom ≫ ef ◁ (λ_ (𝟙 b)).hom ≫ capNil.inv
  let uExpansion : ef ⟶ ef :=
    capNil.hom ≫ ef ◁ identityCap.hom ≫ (ρ_ ef).hom
  have eL : l = lExpansion := hL
  have eU : u = uExpansion := hU
  have hWhole :
      (α_ (𝟙 a) f (𝟙 b)).inv ≫ l ≫ u =
        (α_ (𝟙 a) f (𝟙 b)).inv ≫ lExpansion ≫ uExpansion :=
    (congrArg
      (fun z : middle ⟶ ef => (α_ (𝟙 a) f (𝟙 b)).inv ≫ z ≫ u) eL).trans
      (congrArg
        (fun z : ef ⟶ ef => (α_ (𝟙 a) f (𝟙 b)).inv ≫ lExpansion ≫ z) eU)
  let K (t : middle ⟶ ef ≫ (𝟙 b ≫ 𝟙 b))
      (i : (𝟙 b : b ⟶ b) ⟶ (𝟙 b : b ⟶ b)) : start ⟶ ef :=
    (α_ (𝟙 a) f (𝟙 b)).inv ≫ t ≫
      ef ◁ (λ_ (𝟙 b)).hom ≫ ef ◁ i ≫ (ρ_ ef).hom
  have hCancel :
      ∀ (cSingle : middle ≅ ef ≫ (𝟙 b ≫ 𝟙 b))
        (cNil : ef ≅ ef ≫ 𝟙 b)
        (i : (𝟙 b : b ⟶ b) ≅ (𝟙 b : b ⟶ b)),
        (α_ (𝟙 a) f (𝟙 b)).inv ≫
            (cSingle.hom ≫ ef ◁ (λ_ (𝟙 b)).hom ≫ cNil.inv) ≫
            (cNil.hom ≫ ef ◁ i.hom ≫ (ρ_ ef).hom) =
          K cSingle.hom i.hom := by
    intro cSingle cNil i
    dsimp only [K]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have hCanceled :
      (α_ (𝟙 a) f (𝟙 b)).inv ≫ lExpansion ≫ uExpansion =
        K capSingle.hom identityCap.hom :=
    hCancel capSingle capNil identityCap
  have hCapSingle : capSingle = whiskerLeftIso ef (λ_ (𝟙 b)).symm :=
    @pathEvalConcatIso_singleton B instB a b b f.toPath (𝟙 b)
  have hIdentityCap : identityCap = Iso.refl (𝟙 b) :=
    structuralPathMapId_eq_refl b
  have eCapSingle : capSingle.hom = ef ◁ (λ_ (𝟙 b)).inv :=
    congrArg (fun z : middle ≅ ef ≫ (𝟙 b ≫ 𝟙 b) => z.hom) hCapSingle
  have eIdentityCap : identityCap.hom = 𝟙 (𝟙 b : b ⟶ b) :=
    congrArg
      (fun z : (𝟙 b : b ⟶ b) ≅ (𝟙 b : b ⟶ b) => z.hom) hIdentityCap
  have hSelected :
      K capSingle.hom identityCap.hom =
        K (ef ◁ (λ_ (𝟙 b)).inv) (𝟙 (𝟙 b : b ⟶ b)) :=
    (congrArg
      (fun z : middle ⟶ ef ≫ (𝟙 b ≫ 𝟙 b) => K z identityCap.hom)
      eCapSingle).trans
      (congrArg
        (fun z : (𝟙 b : b ⟶ b) ⟶ (𝟙 b : b ⟶ b) =>
          K (ef ◁ (λ_ (𝟙 b)).inv) z) eIdentityCap)
  have hNative :
      𝟙 a ◁ (ρ_ f).hom =
        K (ef ◁ (λ_ (𝟙 b)).inv) (𝟙 (𝟙 b : b ⟶ b)) := by
    dsimp only [K, ef, middle, start]
    bicategory
  apply InducedCategory.hom_ext (D := (a ⟶ b))
    (F := @pathEval B instB a b)
  change
    𝟙 a ◁ (ρ_ f).hom =
      (α_ (𝟙 a) f (𝟙 b)).inv ≫
        (evaluationFunctor a b).map
          ((concatWhiskerLeftFunctor a b b f.toPath).map
            (singletonMapId b).hom) ≫
        (evaluationFunctor a b).map
          (((concatRightUnitorNatIso a b).app f.toPath).hom)
  exact hNative.trans (hWhole.trans (hCanceled.trans hSelected)).symm

/-- The actual singleton pseudofunctor into the constructed string bicategory.
Its hom functors and unequal-length identity/composition caps are specified. -/
def singletonPseudofunctor :
    @Pseudofunctor B instB (Paths B) (@stringBicategory B instB) := by
  let homFunctors (a b : B) := @singletonFunctor B instB a b
  let identityCaps (a : B) := @singletonMapId B instB a
  let compositionCaps (a b c : B) (f : a ⟶ b) (g : b ⟶ c) :=
    @singletonMapComp B instB a b c f g
  let leftProofs (a b c : B) (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :=
    @singleton_whisker_left B instB a b c f g h η
  let rightProofs (a b c : B) {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :=
    @singleton_whisker_right B instB a b c f f' η g
  let associatorProofs (a b c d : B)
      (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :=
    @singleton_associator B instB a b c d f g h
  let leftUnitorProofs (a b : B) (f : a ⟶ b) :=
    @singleton_left_unitor B instB a b f
  let rightUnitorProofs (a b : B) (f : a ⟶ b) :=
    @singleton_right_unitor B instB a b f
  letI instS : Bicategory.{w, max u v} (Paths B) := @stringBicategory B instB
  let P : @PrelaxFunctor B instB (Paths B) instS :=
    @PrelaxFunctor.mkOfHomFunctors B instB (Paths B) instS
      (fun a : B => (a : Paths B)) homFunctors
  exact {
    toPrelaxFunctor := P
    mapId a := identityCaps a
    mapComp {a b c} f g := compositionCaps a b c f g
    map₂_whisker_left {a b c} f {g h} η := leftProofs a b c f η
    map₂_whisker_right {a b c} {f f'} η g := rightProofs a b c η g
    map₂_associator {a b c d} f g h := associatorProofs a b c d f g h
    map₂_left_unitor {a b} f := leftUnitorProofs a b f
    map₂_right_unitor {a b} f := rightUnitorProofs a b f
  }

/-- The source object is retained as the same native Paths object. -/
@[simp]
theorem singletonPseudofunctor_obj (a : B) :
    (@singletonPseudofunctor B instB).obj a = (a : Paths B) :=
  rfl

/-- The one-cell action is the literal singleton word. -/
@[simp]
theorem singletonPseudofunctor_map {a b : B} (f : a ⟶ b) :
    (@singletonPseudofunctor B instB).map (X := a) (Y := b) f = f.toPath :=
  rfl

/-- The whole two-cell action is the specified singleton functor map. -/
@[simp]
theorem singletonPseudofunctor_map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (@singletonPseudofunctor B instB).map₂ (a := a) (b := b) η =
      (@singletonFunctor B instB a b).map η :=
  rfl

/-- The complete hom functor is the original specified singleton functor. -/
theorem singletonPseudofunctor_mapFunctor (a b : B) :
    @PrelaxFunctor.mapFunctor B instB (Paths B) (@stringBicategory B instB)
        (@Pseudofunctor.toPrelaxFunctor B instB (Paths B) (@stringBicategory B instB)
          (@singletonPseudofunctor B instB)) a b =
      @singletonFunctor B instB a b :=
  rfl

/-- The whole identity comparison is the actual singleton-to-empty Iso. -/
@[simp]
theorem singletonPseudofunctor_mapId (a : B) :
    @Pseudofunctor.mapId B instB (Paths B) (@stringBicategory B instB)
        (@singletonPseudofunctor B instB) a = @singletonMapId B instB a :=
  rfl

/-- The whole compositor is the induced inverse original associator. -/
@[simp]
theorem singletonPseudofunctor_mapComp {a b c : B} (f : a ⟶ b) (g : b ⟶ c) :
    @Pseudofunctor.mapComp B instB (Paths B) (@stringBicategory B instB)
        (@singletonPseudofunctor B instB) a b c f g =
      @singletonMapComp B instB a b c f g :=
  rfl

end CategoryTheory.Bicategory.StrictificationHom
