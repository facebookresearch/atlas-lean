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

public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.ReductionPaths

/-!
# Original word concatenation commutes with cap reduction

Cancellation paths may be placed before or after arbitrary words. Their
interpretations commute with the original concatenation comparison. Thus
normalizing either input first and normalizing the concatenation first have
the same whole comparison map. This supplies the multiplication coherence
needed to pass from signed words to integer loops.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory Reduction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}
  {f g : a ⟶ a}

/-- Cancellation before a composite suffix agrees with cancellation before its first factor. -/
theorem cancelTail_tensor (C : f ≫ g ≅ 𝟙 a) (h k : a ⟶ a) :
    (α_ f (g ≫ h) k ≪≫ whiskerLeftIso f (α_ g h k)) ≪≫ cancelTail C (h ≫ k) =
      whiskerRightIso (cancelTail C h) k := by
  apply Iso.ext
  simp only [cancelTail, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    comp_whiskerRight, Category.assoc]
  rw [pentagon_hom_hom_inv_inv_hom_assoc f g h k,
    ← associator_naturality_left_assoc C.hom h k, ← leftUnitor_whiskerRight h k]

namespace Reduction

namespace CancelStep

/-- Retain an elementary cancellation and append the same arbitrary suffix. -/
def appendRight (zs : List Bool) : {xs ys : List Bool} → CancelStep xs ys →
    CancelStep (xs ++ zs) (ys ++ zs)
  | _, _, .head s xs => .head s (xs ++ zs)
  | _, _, .cons s t => .cons s (appendRight zs t)

end CancelStep

namespace CancelPath

/-- Retain every position in a reduction while appending an arbitrary suffix. -/
def appendRight (zs : List Bool) : {xs ys : List Bool} → CancelPath xs ys →
    CancelPath (xs ++ zs) (ys ++ zs)
  | _, _, .refl xs => .refl (xs ++ zs)
  | _, _, .cons t p => .cons (t.appendRight zs) (appendRight zs p)

/-- Retain every position in a reduction while prepending an arbitrary word. -/
def prependWord : (ss : List Bool) → {xs ys : List Bool} → CancelPath xs ys →
    CancelPath (ss ++ xs) (ss ++ ys)
  | [], _, _, p => p
  | s :: ss, _, _, p => (prependWord ss p).prependLetter s

/-- Reduce both complete inputs, preserving the chronology of their two routes. -/
def appendPair {xs xs' ys ys' : List Bool} (p : CancelPath xs xs') (q : CancelPath ys ys') :
    CancelPath (xs ++ ys) (xs' ++ ys') :=
  (p.appendRight ys).append (q.prependWord xs')

end CancelPath

end Reduction

private theorem trans_whiskerLeftIso_trans (l : a ⟶ a) {x y z t : a ⟶ a}
    (i : x ≅ l ≫ y) (j : y ≅ z) (k : z ≅ t) :
    (i ≪≫ whiskerLeftIso l j) ≪≫ whiskerLeftIso l k = i ≪≫ whiskerLeftIso l (j ≪≫ k) := by
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp, Category.assoc]

/-- Each elementary cancellation commutes with the original suffix concatenation map. -/
theorem cancelStepIso_appendRight (e : a ≌ a) {xs ys : List Bool}
    (t : CancelStep xs ys) (zs : List Bool) :
    wordComposition (signedLetter e) xs zs ≪≫ cancelStepIso e (t.appendRight zs) =
      whiskerRightIso (cancelStepIso e t) (loopWordValue e zs) ≪≫
        wordComposition (signedLetter e) ys zs := by
  induction t with
  | head s xs =>
    let letter := signedLetter e
    let l := letter s
    let m := letter (!s)
    let h := loopWordValue e xs
    let k := loopWordValue e zs
    let cap := signedCap e s
    let word := wordComposition letter xs zs
    let outer := α_ l (m ≫ h) k
    let inner := α_ m h k
    let regroup := outer ≪≫ whiskerLeftIso l inner
    let whiskered := whiskerLeftIso l (whiskerLeftIso m word)
    let beforeCap := cancelTail cap (h ≫ k)
    let afterCap := cancelTail cap (loopWordValue e (xs ++ zs))
    change wordComposition letter (s :: (!s) :: xs) zs ≪≫ afterCap =
      whiskerRightIso (cancelTail cap h) k ≪≫ word
    have outerWord : wordComposition letter (s :: (!s) :: xs) zs =
        outer ≪≫ whiskerLeftIso l (wordComposition letter ((!s) :: xs) zs) :=
      wordComposition_cons letter s ((!s) :: xs) zs
    have innerWord : wordComposition letter ((!s) :: xs) zs = inner ≪≫ whiskerLeftIso m word :=
      wordComposition_cons letter (!s) xs zs
    have split : wordComposition letter (s :: (!s) :: xs) zs = regroup ≪≫ whiskered :=
      Eq.trans outerWord (Eq.trans (congrArg (fun i => outer ≪≫ whiskerLeftIso l i) innerWord)
        (trans_whiskerLeftIso_trans l outer inner (whiskerLeftIso m word)).symm)
    have opened : wordComposition letter (s :: (!s) :: xs) zs ≪≫ afterCap =
        regroup ≪≫ (whiskered ≪≫ afterCap) :=
      Eq.trans (congrArg (fun i => i ≪≫ afterCap) split) (Iso.trans_assoc regroup whiskered afterCap)
    have moved : regroup ≪≫ (whiskered ≪≫ afterCap) = (regroup ≪≫ beforeCap) ≪≫ word :=
      Eq.trans (congrArg (fun i => regroup ≪≫ i) (cancelTail_naturality_iso cap word))
        (Iso.trans_assoc regroup beforeCap word).symm
    have capped : regroup ≪≫ beforeCap = whiskerRightIso (cancelTail cap h) k :=
      cancelTail_tensor cap h k
    exact Eq.trans opened (Eq.trans moved (congrArg (fun i => i ≪≫ word) capped))
  | @cons s xs ys t ih =>
    let letter := signedLetter e
    let l := letter s
    let k := loopWordValue e zs
    let sourceAssoc := α_ l (loopWordValue e xs) k
    let targetAssoc := α_ l (loopWordValue e ys) k
    let sourceWord := wordComposition letter xs zs
    let targetWord := wordComposition letter ys zs
    let step := cancelStepIso e t
    let extendedStep := cancelStepIso e (t.appendRight zs)
    let rightStep := whiskerRightIso step k
    let outerStep := whiskerRightIso (whiskerLeftIso l step) k
    change wordComposition letter (s :: xs) zs ≪≫ whiskerLeftIso l extendedStep =
      outerStep ≪≫ wordComposition letter (s :: ys) zs
    have opened : wordComposition letter (s :: xs) zs ≪≫ whiskerLeftIso l extendedStep =
        sourceAssoc ≪≫ whiskerLeftIso l (sourceWord ≪≫ extendedStep) :=
      Eq.trans (congrArg (fun i => i ≪≫ whiskerLeftIso l extendedStep) (wordComposition_cons letter s xs zs))
        (trans_whiskerLeftIso_trans l sourceAssoc sourceWord extendedStep)
    have reduced : sourceAssoc ≪≫ whiskerLeftIso l (sourceWord ≪≫ extendedStep) =
        sourceAssoc ≪≫ whiskerLeftIso l (rightStep ≪≫ targetWord) :=
      congrArg (fun i => sourceAssoc ≪≫ whiskerLeftIso l i) ih
    have moved : sourceAssoc ≪≫ whiskerLeftIso l rightStep = outerStep ≪≫ targetAssoc := by
      apply Iso.ext
      simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      exact (associator_naturality_middle l step.hom k).symm
    have regrouped : sourceAssoc ≪≫ whiskerLeftIso l (rightStep ≪≫ targetWord) =
        outerStep ≪≫ targetAssoc ≪≫ whiskerLeftIso l targetWord :=
      Eq.trans (trans_whiskerLeftIso_trans l sourceAssoc rightStep targetWord).symm
        (Eq.trans (congrArg (fun i => i ≪≫ whiskerLeftIso l targetWord) moved)
          (Iso.trans_assoc outerStep targetAssoc (whiskerLeftIso l targetWord)))
    have packed : outerStep ≪≫ targetAssoc ≪≫ whiskerLeftIso l targetWord =
        outerStep ≪≫ wordComposition letter (s :: ys) zs :=
      congrArg (fun i => outerStep ≪≫ i) (wordComposition_cons letter s ys zs).symm
    exact Eq.trans opened (Eq.trans reduced (Eq.trans regrouped packed))

/-- An arbitrary whole cancellation path commutes with suffix concatenation. -/
theorem cancelPathIso_appendRight (e : a ≌ a) {xs ys : List Bool}
    (p : CancelPath xs ys) (zs : List Bool) :
    wordComposition (signedLetter e) xs zs ≪≫ cancelPathIso e (p.appendRight zs) =
      whiskerRightIso (cancelPathIso e p) (loopWordValue e zs) ≪≫
        wordComposition (signedLetter e) ys zs := by
  induction p with
  | refl xs => apply Iso.ext; simp [CancelPath.appendRight, cancelPathIso]
  | @cons xs ys ws t p ih =>
    calc
      _ = whiskerRightIso (cancelStepIso e t) (loopWordValue e zs) ≪≫
          wordComposition (signedLetter e) ys zs ≪≫ cancelPathIso e (p.appendRight zs) := by
        simpa only [CancelPath.appendRight, cancelPathIso, Iso.trans_assoc] using congrArg
          (fun i => i ≪≫ cancelPathIso e (p.appendRight zs)) (cancelStepIso_appendRight e t zs)
      _ = whiskerRightIso (cancelStepIso e t) (loopWordValue e zs) ≪≫
          whiskerRightIso (cancelPathIso e p) (loopWordValue e zs) ≪≫
            wordComposition (signedLetter e) ws zs := by rw [ih]
      _ = _ := by
        apply Iso.ext
        simp only [cancelPathIso, Iso.trans_hom, whiskerRightIso_hom,
          comp_whiskerRight, Category.assoc]

/-- An arbitrary whole cancellation path commutes with prefix concatenation. -/
theorem cancelPathIso_prependWord (e : a ≌ a) (ss : List Bool) {xs ys : List Bool}
    (p : CancelPath xs ys) :
    wordComposition (signedLetter e) ss xs ≪≫ cancelPathIso e (p.prependWord ss) =
      whiskerLeftIso (loopWordValue e ss) (cancelPathIso e p) ≪≫
        wordComposition (signedLetter e) ss ys := by
  induction ss with
  | nil =>
    let letter := signedLetter e
    let step := cancelPathIso e p
    change wordComposition letter [] xs ≪≫ step =
      whiskerLeftIso (𝟙 a) step ≪≫ wordComposition letter [] ys
    have natural : (λ_ (loopWordValue e xs)) ≪≫ step =
        whiskerLeftIso (𝟙 a) step ≪≫ (λ_ (loopWordValue e ys)) := by
      apply Iso.ext
      simp only [Iso.trans_hom, whiskerLeftIso_hom]
      exact (leftUnitor_naturality step.hom).symm
    exact Eq.trans (congrArg (fun i => i ≪≫ step) (wordComposition_left_unit letter xs))
      (Eq.trans natural
        (congrArg (fun i => whiskerLeftIso (𝟙 a) step ≪≫ i) (wordComposition_left_unit letter ys).symm))
  | cons s ss ih =>
    let letter := signedLetter e
    let l := letter s
    let h := loopWordValue e ss
    let sourceAssoc := α_ l h (loopWordValue e xs)
    let targetAssoc := α_ l h (loopWordValue e ys)
    let sourceWord := wordComposition letter ss xs
    let targetWord := wordComposition letter ss ys
    let step := cancelPathIso e p
    let path := p.prependWord ss
    let extendedStep := cancelPathIso e path
    let liftedStep := cancelPathIso e (path.prependLetter s)
    let leftStep := whiskerLeftIso h step
    let outerStep := whiskerLeftIso (l ≫ h) step
    change wordComposition letter (s :: ss) xs ≪≫ liftedStep =
      outerStep ≪≫ wordComposition letter (s :: ss) ys
    have lifted : liftedStep = whiskerLeftIso l extendedStep := cancelPathIso_prependLetter e s path
    have regrouping :
        (sourceAssoc ≪≫ whiskerLeftIso l sourceWord) ≪≫ liftedStep =
          sourceAssoc ≪≫ whiskerLeftIso l (sourceWord ≪≫ extendedStep) :=
      Eq.trans (congrArg (fun i => (sourceAssoc ≪≫ whiskerLeftIso l sourceWord) ≪≫ i) lifted)
        (trans_whiskerLeftIso_trans l sourceAssoc sourceWord extendedStep)
    have opened : wordComposition letter (s :: ss) xs ≪≫ liftedStep =
        sourceAssoc ≪≫ whiskerLeftIso l (sourceWord ≪≫ extendedStep) :=
      Eq.trans (congrArg (fun i => i ≪≫ liftedStep) (wordComposition_cons letter s ss xs)) regrouping
    have reduced : sourceAssoc ≪≫ whiskerLeftIso l (sourceWord ≪≫ extendedStep) =
        sourceAssoc ≪≫ whiskerLeftIso l (leftStep ≪≫ targetWord) :=
      congrArg (fun i => sourceAssoc ≪≫ whiskerLeftIso l i) ih
    have moved : sourceAssoc ≪≫ whiskerLeftIso l leftStep = outerStep ≪≫ targetAssoc := by
      apply Iso.ext
      simp only [Iso.trans_hom, whiskerLeftIso_hom]
      exact (associator_naturality_right l h step.hom).symm
    have regrouped : sourceAssoc ≪≫ whiskerLeftIso l (leftStep ≪≫ targetWord) =
        outerStep ≪≫ targetAssoc ≪≫ whiskerLeftIso l targetWord :=
      Eq.trans (trans_whiskerLeftIso_trans l sourceAssoc leftStep targetWord).symm
        (Eq.trans (congrArg (fun i => i ≪≫ whiskerLeftIso l targetWord) moved)
          (Iso.trans_assoc outerStep targetAssoc (whiskerLeftIso l targetWord)))
    have packed : outerStep ≪≫ targetAssoc ≪≫ whiskerLeftIso l targetWord =
        outerStep ≪≫ wordComposition letter (s :: ss) ys :=
      congrArg (fun i => outerStep ≪≫ i) (wordComposition_cons letter s ss ys).symm
    exact Eq.trans opened (Eq.trans reduced (Eq.trans regrouped packed))

/-- The actual two-input cap route commutes with the whole original word comparison. -/
theorem cancelPathIso_appendPair (e : a ≌ a) {xs xs' ys ys' : List Bool}
    (p : CancelPath xs xs') (q : CancelPath ys ys') :
    wordComposition (signedLetter e) xs ys ≪≫ cancelPathIso e (p.appendPair q) =
      whiskerRightIso (cancelPathIso e p) (loopWordValue e ys) ≪≫
        whiskerLeftIso (loopWordValue e xs') (cancelPathIso e q) ≪≫
          wordComposition (signedLetter e) xs' ys' := by
  calc
    _ = whiskerRightIso (cancelPathIso e p) (loopWordValue e ys) ≪≫
        wordComposition (signedLetter e) xs' ys ≪≫ cancelPathIso e (q.prependWord xs') := by
      simpa only [CancelPath.appendPair, cancelPathIso_append, Iso.trans_assoc] using congrArg
        (fun i => i ≪≫ cancelPathIso e (q.prependWord xs')) (cancelPathIso_appendRight e p ys)
    _ = _ := by rw [cancelPathIso_prependWord]

/-- Normalizing both inputs first gives the same full map as normalizing their concatenation first. -/
theorem normalizeWord_append (e : a ≌ a) (xs ys : List Bool) :
    wordComposition (signedLetter e) xs ys ≪≫ normalizeWord e (xs ++ ys) ≪≫
        eqToIso (congrArg (loopWordValue e) (reduceWord_append_reduceWord xs ys).symm) =
      whiskerRightIso (normalizeWord e xs) (loopWordValue e ys) ≪≫
        whiskerLeftIso (loopWordValue e (reduceWord xs)) (normalizeWord e ys) ≪≫
          wordComposition (signedLetter e) (reduceWord xs) (reduceWord ys) ≪≫
            normalizeWord e (reduceWord xs ++ reduceWord ys) := by
  let p := (CancelPath.normalizePath xs).appendPair (CancelPath.normalizePath ys)
  calc
    _ = wordComposition (signedLetter e) xs ys ≪≫ cancelPathIso e p ≪≫
          normalizeWord e (reduceWord xs ++ reduceWord ys) := by
      simpa only [Iso.trans_assoc] using congrArg
        (fun i => wordComposition (signedLetter e) xs ys ≪≫ i) (normalizeWord_path e p)
    _ = _ := by
      simpa only [cancelPathIso_normalizePath, Iso.trans_assoc] using congrArg
        (fun i => i ≪≫ normalizeWord e (reduceWord xs ++ reduceWord ys))
        (cancelPathIso_appendPair e (CancelPath.normalizePath xs) (CancelPath.normalizePath ys))

end CategoryTheory.Bicategory.CoherentLoop
