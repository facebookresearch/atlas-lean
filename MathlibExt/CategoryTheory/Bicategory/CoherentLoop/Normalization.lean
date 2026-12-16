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

public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Reduction
public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Trivialization

/-!
# Canonical loop-word normalization using both prescribed caps

The normalization isomorphism is constructed recursively from the actual unit
and counit of one adjoint equivalence. The two critical overlaps are its two
triangle identities transported through an arbitrary suffix. Compatibility
with a cancellation is proved, rather than supplied as an action law.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory
open Reduction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}
  {f g h h' : a ⟶ a}

/-- Cancel an adjacent pair before an arbitrary suffix through the original associator. -/
def cancelTail (C : f ≫ g ≅ 𝟙 a) (h : a ⟶ a) : f ≫ (g ≫ h) ≅ h :=
  (α_ f g h).symm ≪≫ whiskerRightIso C h ≪≫ λ_ h

private theorem cancelTail_hom (C : f ≫ g ≅ 𝟙 a) (h : a ⟶ a) :
    (cancelTail C h).hom = (α_ f g h).inv ≫ C.hom ▷ h ≫ (λ_ h).hom := by
  simp only [cancelTail, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom]

private theorem whiskerLeftIso_trans' (k : a ⟶ a) (i : f ≅ g) (j : g ≅ h) :
    whiskerLeftIso k (i ≪≫ j) = whiskerLeftIso k i ≪≫ whiskerLeftIso k j := by
  apply Iso.ext
  simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp]

/-- Naturality retains arbitrary suffix two-cells, including noninvertible ones. -/
theorem cancelTail_naturality (C : f ≫ g ≅ 𝟙 a) (η : h ⟶ h') :
    f ◁ g ◁ η ≫ (cancelTail C h').hom = (cancelTail C h).hom ≫ η := by
  simp only [cancelTail_hom, Category.assoc]
  calc
    _ = (α_ f g h).inv ≫ (f ≫ g) ◁ η ≫ C.hom ▷ h' ≫ (λ_ h').hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => t ≫ C.hom ▷ h' ≫ (λ_ h').hom)
        (associator_inv_naturality_right f g η)
    _ = (α_ f g h).inv ≫ C.hom ▷ h ≫ (𝟙 a) ◁ η ≫ (λ_ h').hom := by
      simpa only [Category.assoc] using congrArg
        (fun t => (α_ f g h).inv ≫ t ≫ (λ_ h').hom) (whisker_exchange C.hom η)
    _ = _ := by rw [leftUnitor_naturality η]

/-- The whole isomorphism form of suffix naturality. -/
theorem cancelTail_naturality_iso (C : f ≫ g ≅ 𝟙 a) (i : h ≅ h') :
    whiskerLeftIso f (whiskerLeftIso g i) ≪≫ cancelTail C h' = cancelTail C h ≪≫ i :=
  Iso.ext (cancelTail_naturality C i.hom)

/-- The prescribed positive critical overlap remains equal under an arbitrary suffix. -/
theorem cancelTail_positive_overlap (e : a ≌ a) (h : a ⟶ a) :
    whiskerLeftIso e.hom (cancelTail e.counit h) = cancelTail e.unit.symm (e.hom ≫ h) := by
  let p := α_ (e.hom ≫ e.inv) e.hom h ≪≫ α_ e.hom e.inv (e.hom ≫ h)
  have comparison :
      p ≪≫ whiskerLeftIso e.hom (cancelTail e.counit h) =
        p ≪≫ cancelTail e.unit.symm (e.hom ≫ h) := by
    calc
      _ = whiskerRightIso
          (α_ e.hom e.inv e.hom ≪≫ whiskerLeftIso e.hom e.counit ≪≫ ρ_ e.hom) h := by
        apply Iso.ext
        simp only [p, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          cancelTail_hom, whiskerLeft_comp]
        bicategory
      _ = whiskerRightIso (whiskerRightIso e.unit.symm e.hom ≪≫ λ_ e.hom) h := by
        simpa only [forwardInverseCap, inverseForwardCap] using congrArg
          (fun i => whiskerRightIso i h) (positive_overlap e).symm
      _ = _ := by
        apply Iso.ext
        simp only [p, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
          cancelTail_hom, whiskerRight_comp]
        bicategory
  apply Iso.ext
  exact (cancel_epi p.hom).mp (by simpa only [Iso.trans_hom] using congrArg Iso.hom comparison)

/-- The prescribed negative critical overlap remains equal under an arbitrary suffix. -/
theorem cancelTail_negative_overlap (e : a ≌ a) (h : a ⟶ a) :
    whiskerLeftIso e.inv (cancelTail e.unit.symm h) = cancelTail e.counit (e.inv ≫ h) := by
  let p := α_ (e.inv ≫ e.hom) e.inv h ≪≫ α_ e.inv e.hom (e.inv ≫ h)
  have comparison :
      p ≪≫ whiskerLeftIso e.inv (cancelTail e.unit.symm h) =
        p ≪≫ cancelTail e.counit (e.inv ≫ h) := by
    calc
      _ = whiskerRightIso
          (α_ e.inv e.hom e.inv ≪≫ whiskerLeftIso e.inv e.unit.symm ≪≫ ρ_ e.inv) h := by
        apply Iso.ext
        simp only [p, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
          cancelTail_hom, whiskerLeft_comp]
        bicategory
      _ = whiskerRightIso (whiskerRightIso e.counit e.inv ≪≫ λ_ e.inv) h := by
        simpa only [forwardInverseCap, inverseForwardCap] using congrArg
          (fun i => whiskerRightIso i h) (negative_overlap e).symm
      _ = _ := by
        apply Iso.ext
        simp only [p, Iso.trans_hom, whiskerRightIso_hom, cancelTail_hom, whiskerRight_comp]
        bicategory
  apply Iso.ext
  exact (cancel_epi p.hom).mp (by simpa only [Iso.trans_hom] using congrArg Iso.hom comparison)

/-- The original cap for either orientation, with no change of adjointification. -/
def signedCap (e : a ≌ a) : (s : Bool) → signedLetter e s ≫ signedLetter e (!s) ≅ 𝟙 a
  | true => e.unit.symm
  | false => e.counit

/-- The literal evaluation of a chronological signed word. -/
abbrev loopWordValue (e : a ≌ a) (xs : List Bool) : a ⟶ a := wordValue (signedLetter e) xs

/-- The comparison for one deterministic push uses precisely the relevant original cap. -/
def pushComparison (e : a ≌ a) :
    (s : Bool) → (xs : List Bool) → signedLetter e s ≫ loopWordValue e xs ≅
      loopWordValue e (pushLetter s xs)
  | true, false :: xs => cancelTail e.unit.symm (loopWordValue e xs)
  | false, true :: xs => cancelTail e.counit (loopWordValue e xs)
  | true, true :: _xs => Iso.refl _
  | false, false :: _xs => Iso.refl _
  | true, [] => Iso.refl _
  | false, [] => Iso.refl _

/-- A canonical isomorphism to the computed reduced word, using both chosen caps. -/
def normalizeWord (e : a ≌ a) :
    (xs : List Bool) → loopWordValue e xs ≅ loopWordValue e (reduceWord xs)
  | [] => Iso.refl _
  | s :: xs => whiskerLeftIso (signedLetter e s) (normalizeWord e xs) ≪≫
      pushComparison e s (reduceWord xs) ≪≫
        eqToIso (congrArg (loopWordValue e) (reduceWord_cons s xs).symm)

/-- Both ways to perform opposite pushes agree with the original cap on reduced words. -/
theorem pushComparison_not_pushComparison (e : a ≌ a) (s : Bool) {xs : List Bool}
    (h : Reduced xs) :
    whiskerLeftIso (signedLetter e s) (pushComparison e (!s) xs) ≪≫
        pushComparison e s (pushLetter (!s) xs) ≪≫
          eqToIso (congrArg (loopWordValue e) (pushLetter_not_pushLetter s h)) =
      cancelTail (signedCap e s) (loopWordValue e xs) := by
  cases xs with
  | nil =>
    cases s
    · change
        whiskerLeftIso e.inv (Iso.refl (e.hom ≫ 𝟙 a)) ≪≫
            cancelTail e.counit (𝟙 a) ≪≫ eqToIso (rfl : 𝟙 a = 𝟙 a) =
          cancelTail e.counit (𝟙 a)
      apply Iso.ext
      simp only [eqToIso_refl, Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom,
        Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    · change
        whiskerLeftIso e.hom (Iso.refl (e.inv ≫ 𝟙 a)) ≪≫
            cancelTail e.unit.symm (𝟙 a) ≪≫ eqToIso (rfl : 𝟙 a = 𝟙 a) =
          cancelTail e.unit.symm (𝟙 a)
      apply Iso.ext
      simp only [eqToIso_refl, Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom,
        Iso.refl_hom, whiskerLeft_id, Category.id_comp]
  | cons t ts =>
    by_cases ht : t = s
    · subst t
      cases ts with
      | nil =>
        cases s
        · change
            whiskerLeftIso e.inv (cancelTail e.unit.symm (𝟙 a)) ≪≫
                Iso.refl (e.inv ≫ 𝟙 a) ≪≫ eqToIso (rfl : e.inv ≫ 𝟙 a = e.inv ≫ 𝟙 a) =
              cancelTail e.counit (e.inv ≫ 𝟙 a)
          simpa only [eqToIso_refl, Iso.trans_refl] using cancelTail_negative_overlap e (𝟙 a)
        · change
            whiskerLeftIso e.hom (cancelTail e.counit (𝟙 a)) ≪≫
                Iso.refl (e.hom ≫ 𝟙 a) ≪≫ eqToIso (rfl : e.hom ≫ 𝟙 a = e.hom ≫ 𝟙 a) =
              cancelTail e.unit.symm (e.hom ≫ 𝟙 a)
          simpa only [eqToIso_refl, Iso.trans_refl] using cancelTail_positive_overlap e (𝟙 a)
      | cons u us =>
        have hu : s = u := (List.isChain_cons_cons.mp h).1
        subst u
        cases s
        · let tail := loopWordValue e (false :: us)
          change
            whiskerLeftIso e.inv (cancelTail e.unit.symm tail) ≪≫
                Iso.refl (e.inv ≫ tail) ≪≫ eqToIso (rfl : e.inv ≫ tail = e.inv ≫ tail) =
              cancelTail e.counit (e.inv ≫ tail)
          simpa only [eqToIso_refl, Iso.trans_refl] using cancelTail_negative_overlap e tail
        · let tail := loopWordValue e (true :: us)
          change
            whiskerLeftIso e.hom (cancelTail e.counit tail) ≪≫
                Iso.refl (e.hom ≫ tail) ≪≫ eqToIso (rfl : e.hom ≫ tail = e.hom ≫ tail) =
              cancelTail e.unit.symm (e.hom ≫ tail)
          simpa only [eqToIso_refl, Iso.trans_refl] using cancelTail_positive_overlap e tail
    · have ht' : t = !s := by cases s <;> cases t <;> simp_all
      subst t
      cases s
      · let tail := loopWordValue e (true :: ts)
        change
          whiskerLeftIso e.inv (Iso.refl (e.hom ≫ tail)) ≪≫
              cancelTail e.counit tail ≪≫ eqToIso (rfl : tail = tail) =
            cancelTail e.counit tail
        apply Iso.ext
        simp only [eqToIso_refl, Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom,
          Iso.refl_hom, whiskerLeft_id, Category.id_comp]
      · let tail := loopWordValue e (false :: ts)
        change
          whiskerLeftIso e.hom (Iso.refl (e.inv ≫ tail)) ≪≫
              cancelTail e.unit.symm tail ≪≫ eqToIso (rfl : tail = tail) =
            cancelTail e.unit.symm tail
        apply Iso.ext
        simp only [eqToIso_refl, Iso.trans_refl, Iso.trans_hom, whiskerLeftIso_hom,
          Iso.refl_hom, whiskerLeft_id, Category.id_comp]

/-- Equality transport in the argument of a push retains its actual comparison. -/
theorem pushComparison_transport (e : a ≌ a) (s : Bool) {xs ys : List Bool} (h : xs = ys) :
    pushComparison e s xs ≪≫ eqToIso (congrArg (loopWordValue e) (congrArg (pushLetter s) h)) =
      whiskerLeftIso (signedLetter e s) (eqToIso (congrArg (loopWordValue e) h)) ≪≫
        pushComparison e s ys := by
  subst ys
  apply Iso.ext
  simp

private theorem iso_trans_six_grouped {D : Type*} [Category D] {a b c d e f g : D}
    (i : a ≅ b) (j : b ≅ c) (k : c ≅ d) (m : d ≅ e) (n : e ≅ f) (p : f ≅ g) :
    ((i ≪≫ j ≪≫ k) ≪≫ m ≪≫ n) ≪≫ p = i ≪≫ j ≪≫ (k ≪≫ m) ≪≫ (n ≪≫ p) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Category.assoc]

/-- The normalization agrees with the actual cancellation of any adjacent opposite pair. -/
theorem normalizeWord_head_cancel (e : a ≌ a) (s : Bool) (xs : List Bool) :
    normalizeWord e (s :: (!s) :: xs) ≪≫
        eqToIso (congrArg (loopWordValue e) (reduceWord_cancel s xs)) =
      cancelTail (signedCap e s) (loopWordValue e xs) ≪≫ normalizeWord e xs := by
  calc
    _ = whiskerLeftIso (signedLetter e s)
          (whiskerLeftIso (signedLetter e (!s)) (normalizeWord e xs)) ≪≫
        (whiskerLeftIso (signedLetter e s) (pushComparison e (!s) (reduceWord xs)) ≪≫
          pushComparison e s (pushLetter (!s) (reduceWord xs)) ≪≫
            eqToIso (congrArg (loopWordValue e)
              (pushLetter_not_pushLetter s (reduceWord_reduced xs)))) := by
      let L := loopWordValue e
      let letter := signedLetter e s
      let first := whiskerLeftIso (signedLetter e (!s)) (normalizeWord e xs)
      let push := pushComparison e (!s) (reduceWord xs)
      let innerCast := eqToIso (congrArg L (reduceWord_cons (!s) xs).symm)
      let outerPush := pushComparison e s (reduceWord ((!s) :: xs))
      let outerCast := eqToIso (congrArg L (reduceWord_cons s ((!s) :: xs)).symm)
      let cancelCast := eqToIso (congrArg L (reduceWord_cancel s xs))
      let i := whiskerLeftIso letter first
      let j := whiskerLeftIso letter push
      let k := whiskerLeftIso letter innerCast
      let actualPush := pushComparison e s (pushLetter (!s) (reduceWord xs))
      let middleCast := eqToIso (congrArg L (congrArg (pushLetter s) (reduceWord_cons (!s) xs).symm))
      let undoCast := eqToIso (congrArg L (pushLetter_not_pushLetter s (reduceWord_reduced xs)))
      have distributed : whiskerLeftIso letter (first ≪≫ push ≪≫ innerCast) = i ≪≫ j ≪≫ k :=
        (whiskerLeftIso_trans' letter first (push ≪≫ innerCast)).trans
          (congrArg (fun q => i ≪≫ q) (whiskerLeftIso_trans' letter push innerCast))
      have move : k ≪≫ outerPush = actualPush ≪≫ middleCast :=
        (pushComparison_transport e s (reduceWord_cons (!s) xs).symm).symm
      have casts : middleCast ≪≫ (outerCast ≪≫ cancelCast) = undoCast := by
        simp only [middleCast, outerCast, cancelCast, undoCast, eqToIso_trans]
      calc
        _ = (whiskerLeftIso letter (first ≪≫ push ≪≫ innerCast) ≪≫ outerPush ≪≫ outerCast) ≪≫
              cancelCast := rfl
        _ = ((i ≪≫ j ≪≫ k) ≪≫ outerPush ≪≫ outerCast) ≪≫ cancelCast :=
          congrArg (fun q => (q ≪≫ outerPush ≪≫ outerCast) ≪≫ cancelCast) distributed
        _ = i ≪≫ j ≪≫ (k ≪≫ outerPush) ≪≫ (outerCast ≪≫ cancelCast) :=
          iso_trans_six_grouped i j k outerPush outerCast cancelCast
        _ = i ≪≫ j ≪≫ (actualPush ≪≫ middleCast) ≪≫ (outerCast ≪≫ cancelCast) :=
          congrArg (fun q => i ≪≫ j ≪≫ q ≪≫ (outerCast ≪≫ cancelCast)) move
        _ = i ≪≫ j ≪≫ actualPush ≪≫ (middleCast ≪≫ (outerCast ≪≫ cancelCast)) :=
          congrArg (fun q => i ≪≫ j ≪≫ q) (Iso.trans_assoc actualPush middleCast (outerCast ≪≫ cancelCast))
        _ = _ := congrArg (fun q => i ≪≫ j ≪≫ actualPush ≪≫ q) casts
    _ = whiskerLeftIso (signedLetter e s)
          (whiskerLeftIso (signedLetter e (!s)) (normalizeWord e xs)) ≪≫
        cancelTail (signedCap e s) (loopWordValue e (reduceWord xs)) := by
      rw [pushComparison_not_pushComparison e s (reduceWord_reduced xs)]
    _ = _ := cancelTail_naturality_iso (signedCap e s) (normalizeWord e xs)

/-- The isomorphism of an elementary cancellation retains its complete position. -/
def cancelStepIso (e : a ≌ a) : {xs ys : List Bool} → CancelStep xs ys →
    (loopWordValue e xs ≅ loopWordValue e ys)
  | _, _, .head s xs => cancelTail (signedCap e s) (loopWordValue e xs)
  | _, _, .cons s t => whiskerLeftIso (signedLetter e s) (cancelStepIso e t)

/-- The normalization commutes with every actual elementary cancellation map. -/
theorem normalizeWord_step (e : a ≌ a) {xs ys : List Bool} (t : CancelStep xs ys) :
    normalizeWord e xs ≪≫ eqToIso (congrArg (loopWordValue e) t.reduceWord_eq) =
      cancelStepIso e t ≪≫ normalizeWord e ys := by
  induction t with
  | head s xs => exact normalizeWord_head_cancel e s xs
  | @cons s xs ys t ih =>
    calc
      _ = whiskerLeftIso (signedLetter e s) (normalizeWord e xs) ≪≫
          whiskerLeftIso (signedLetter e s)
            (eqToIso (congrArg (loopWordValue e) t.reduceWord_eq)) ≪≫
          pushComparison e s (reduceWord ys) ≪≫
            eqToIso (congrArg (loopWordValue e) (reduceWord_cons s ys).symm) := by
        let L := loopWordValue e
        let leadingIso := whiskerLeftIso (signedLetter e s) (normalizeWord e xs)
        let oldPush := pushComparison e s (reduceWord xs)
        let oldCast := eqToIso (congrArg L (reduceWord_cons s xs).symm)
        let consCast := eqToIso (congrArg L (CancelStep.cons s t).reduceWord_eq)
        let middleCast := eqToIso (congrArg L (congrArg (pushLetter s) t.reduceWord_eq))
        let newCast := eqToIso (congrArg L (reduceWord_cons s ys).symm)
        let newPush := pushComparison e s (reduceWord ys)
        let whiskeredCast := whiskerLeftIso (signedLetter e s) (eqToIso (congrArg L t.reduceWord_eq))
        have transports : oldCast ≪≫ consCast = middleCast ≪≫ newCast := by
          simp only [oldCast, consCast, middleCast, newCast, eqToIso_trans]
        have move := congrArg (fun q => leadingIso ≪≫ q ≪≫ newCast)
          (pushComparison_transport e s t.reduceWord_eq)
        calc
          _ = (leadingIso ≪≫ oldPush ≪≫ oldCast) ≪≫ consCast := rfl
          _ = leadingIso ≪≫ ((oldPush ≪≫ oldCast) ≪≫ consCast) :=
            Iso.trans_assoc leadingIso (oldPush ≪≫ oldCast) consCast
          _ = leadingIso ≪≫ oldPush ≪≫ (oldCast ≪≫ consCast) :=
            congrArg (fun q => leadingIso ≪≫ q) (Iso.trans_assoc oldPush oldCast consCast)
          _ = leadingIso ≪≫ oldPush ≪≫ (middleCast ≪≫ newCast) :=
            congrArg (fun q => leadingIso ≪≫ oldPush ≪≫ q) transports
          _ = leadingIso ≪≫ (oldPush ≪≫ middleCast) ≪≫ newCast :=
            congrArg (fun q => leadingIso ≪≫ q) (Iso.trans_assoc oldPush middleCast newCast).symm
          _ = leadingIso ≪≫ (whiskeredCast ≪≫ newPush) ≪≫ newCast := move
          _ = _ := congrArg (fun q => leadingIso ≪≫ q) (Iso.trans_assoc whiskeredCast newPush newCast)
      _ = whiskerLeftIso (signedLetter e s)
          (normalizeWord e xs ≪≫ eqToIso (congrArg (loopWordValue e) t.reduceWord_eq)) ≪≫
          pushComparison e s (reduceWord ys) ≪≫
            eqToIso (congrArg (loopWordValue e) (reduceWord_cons s ys).symm) := by
        rw [whiskerLeftIso_trans']
        simp only [Iso.trans_assoc]
      _ = whiskerLeftIso (signedLetter e s) (cancelStepIso e t ≪≫ normalizeWord e ys) ≪≫
          pushComparison e s (reduceWord ys) ≪≫
            eqToIso (congrArg (loopWordValue e) (reduceWord_cons s ys).symm) := by rw [ih]
      _ = _ := by
        let letter := signedLetter e s
        let tailCancel := cancelStepIso e t
        let tailNorm := normalizeWord e ys
        let push := pushComparison e s (reduceWord ys)
        let endpoint := eqToIso (congrArg (loopWordValue e) (reduceWord_cons s ys).symm)
        let i := whiskerLeftIso letter tailCancel
        let j := whiskerLeftIso letter tailNorm
        change whiskerLeftIso letter (tailCancel ≪≫ tailNorm) ≪≫ push ≪≫ endpoint =
          i ≪≫ j ≪≫ push ≪≫ endpoint
        exact (congrArg (fun q => q ≪≫ push ≪≫ endpoint)
          (whiskerLeftIso_trans' letter tailCancel tailNorm)).trans (Iso.trans_assoc i j (push ≪≫ endpoint))

/-- The canonical comparison between words representing the same reduced word. -/
def reducedWordComparison (e : a ≌ a) {xs ys : List Bool} (h : reduceWord xs = reduceWord ys) :
    loopWordValue e xs ≅ loopWordValue e ys :=
  normalizeWord e xs ≪≫ eqToIso (congrArg (loopWordValue e) h) ≪≫ (normalizeWord e ys).symm

/-- The canonical comparison is the same actual elementary cap pasting. -/
theorem cancelStepIso_eq_reducedWordComparison (e : a ≌ a) {xs ys : List Bool}
    (t : CancelStep xs ys) : cancelStepIso e t = reducedWordComparison e t.reduceWord_eq := by
  apply Iso.ext
  apply (cancel_mono (normalizeWord e ys).hom).mp
  simpa only [reducedWordComparison, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
    (congrArg Iso.hom (normalizeWord_step e t)).symm

end CategoryTheory.Bicategory.CoherentLoop
