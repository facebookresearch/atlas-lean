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

public import MathlibExt.CategoryTheory.Bicategory.CoherentLoop.Normalization

/-!
# Cancellation paths descend through the actual loop caps

An elementary reduction retains its position and orientation. Every complete
reduction path is interpreted by composing its original cap pastings. The
normalization comparison proves that all such paths with the same endpoints
give the same whole isomorphism. The comparison theorem uses the two actual
adjoint-equivalence triangles; path independence is not an input law.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

open CategoryTheory Category Bicategory Reduction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a : B}

namespace Reduction

/-- A chronological sequence of actual elementary cancellations. -/
inductive CancelPath : List Bool → List Bool → Type
  | refl (xs : List Bool) : CancelPath xs xs
  | cons {xs ys zs : List Bool} (t : CancelStep xs ys) (p : CancelPath ys zs) : CancelPath xs zs

namespace CancelPath

/-- Concatenate two chronological cancellation paths at their common endpoint. -/
def append {xs ys zs : List Bool} : CancelPath xs ys → CancelPath ys zs → CancelPath xs zs
  | .refl _, q => q
  | .cons t p, q => .cons t (append p q)

/-- Prefix a fixed letter to every stage of a cancellation path. -/
def prependLetter (s : Bool) : {xs ys : List Bool} → CancelPath xs ys →
    CancelPath (s :: xs) (s :: ys)
  | _, _, .refl xs => .refl (s :: xs)
  | _, _, .cons t p => .cons (.cons s t) (prependLetter s p)

theorem reduceWord_eq {xs ys : List Bool} : CancelPath xs ys → reduceWord xs = reduceWord ys
  | .refl _ => rfl
  | .cons t p => t.reduceWord_eq.trans p.reduceWord_eq

theorem eq_of_reduced {xs ys : List Bool} (h : Reduced xs) (p : CancelPath xs ys) : xs = ys := by
  cases p with
  | refl xs => rfl
  | cons t p => exact (h.no_cancelStep t).elim

/-- The elementary path implementing one deterministic push. -/
def pushPath : (s : Bool) → (xs : List Bool) → CancelPath (s :: xs) (pushLetter s xs)
  | true, false :: xs => .cons (.head true xs) (.refl xs)
  | false, true :: xs => .cons (.head false xs) (.refl xs)
  | true, true :: _xs => .refl _
  | false, false :: _xs => .refl _
  | true, [] => .refl _
  | false, [] => .refl _

/-- The deterministic complete reduction path to the computed normal form. -/
def normalizePath : (xs : List Bool) → CancelPath xs (reduceWord xs)
  | [] => .refl []
  | s :: xs => (reduceWord_cons s xs).symm ▸
      append (prependLetter s (normalizePath xs)) (pushPath s (reduceWord xs))

end CancelPath

end Reduction

/-- Interpret a complete cancellation path by its actual chronological cap composites. -/
def cancelPathIso (e : a ≌ a) : {xs ys : List Bool} → CancelPath xs ys →
    (loopWordValue e xs ≅ loopWordValue e ys)
  | _, _, .refl _ => Iso.refl _
  | _, _, .cons t p => cancelStepIso e t ≪≫ cancelPathIso e p

theorem cancelPathIso_append (e : a ≌ a) {xs ys zs : List Bool}
    (p : CancelPath xs ys) (q : CancelPath ys zs) :
    cancelPathIso e (p.append q) = cancelPathIso e p ≪≫ cancelPathIso e q := by
  revert q
  induction p with
  | refl xs =>
    intro q
    exact (Iso.refl_trans (cancelPathIso e q)).symm
  | cons t p ih =>
    intro q
    let headIso := cancelStepIso e t
    let tailIso := cancelPathIso e p
    let lastIso := cancelPathIso e q
    change headIso ≪≫ cancelPathIso e (p.append q) = (headIso ≪≫ tailIso) ≪≫ lastIso
    exact (congrArg (fun i => headIso ≪≫ i) (ih q)).trans (Iso.trans_assoc headIso tailIso lastIso).symm

theorem cancelPathIso_prependLetter (e : a ≌ a) (s : Bool) {xs ys : List Bool}
    (p : CancelPath xs ys) :
    cancelPathIso e (p.prependLetter s) = whiskerLeftIso (signedLetter e s) (cancelPathIso e p) := by
  induction p with
  | refl xs =>
    change Iso.refl (signedLetter e s ≫ loopWordValue e xs) =
      whiskerLeftIso (signedLetter e s) (Iso.refl (loopWordValue e xs))
    apply Iso.ext
    simp only [Iso.refl_hom, whiskerLeftIso_hom, whiskerLeft_id]
  | cons t p ih =>
    let letter := signedLetter e s
    let headIso := cancelStepIso e t
    let tailIso := cancelPathIso e p
    change whiskerLeftIso letter headIso ≪≫ cancelPathIso e (p.prependLetter s) =
      whiskerLeftIso letter (headIso ≪≫ tailIso)
    calc
      _ = whiskerLeftIso letter headIso ≪≫ whiskerLeftIso letter tailIso :=
        congrArg (fun i => whiskerLeftIso letter headIso ≪≫ i) ih
      _ = _ := by
        apply Iso.ext
        simp only [Iso.trans_hom, whiskerLeftIso_hom, whiskerLeft_comp]

theorem cancelPathIso_pushPath (e : a ≌ a) (s : Bool) (xs : List Bool) :
    cancelPathIso e (CancelPath.pushPath s xs) = pushComparison e s xs := by
  cases xs with
  | nil => cases s <;> rfl
  | cons t ts =>
    cases s <;> cases t
    · rfl
    · exact Iso.trans_refl (cancelTail e.counit (loopWordValue e ts))
    · exact Iso.trans_refl (cancelTail e.unit.symm (loopWordValue e ts))
    · rfl

/-- The canonical normalization is exactly the actual cap reduction path. -/
theorem cancelPathIso_normalizePath (e : a ≌ a) (xs : List Bool) :
    cancelPathIso e (CancelPath.normalizePath xs) = normalizeWord e xs := by
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    have transport {zs zs' : List Bool} (h : zs = zs') (p : CancelPath (s :: xs) zs) :
        cancelPathIso e (h ▸ p) = cancelPathIso e p ≪≫ eqToIso (congrArg (loopWordValue e) h) := by
      cases h
      exact (Iso.trans_refl (cancelPathIso e p)).symm
    let letter := signedLetter e s
    let tailPath := CancelPath.normalizePath xs
    let liftedPath := tailPath.prependLetter s
    let pushPath := CancelPath.pushPath s (reduceWord xs)
    let endpointEq := (reduceWord_cons s xs).symm
    let endpoint := eqToIso (congrArg (loopWordValue e) endpointEq)
    let pushIso := pushComparison e s (reduceWord xs)
    let normalizedPath : CancelPath (s :: xs) (reduceWord (s :: xs)) :=
      endpointEq ▸ liftedPath.append pushPath
    change cancelPathIso e (xs := s :: xs) (ys := reduceWord (s :: xs)) normalizedPath =
      whiskerLeftIso letter (normalizeWord e xs) ≪≫ pushIso ≪≫ endpoint
    let whisker (i : loopWordValue e xs ≅ loopWordValue e (reduceWord xs)) :
        loopWordValue e (s :: xs) ≅ loopWordValue e (s :: reduceWord xs) :=
      whiskerLeftIso letter i
    let liftedIso : loopWordValue e (s :: xs) ≅ loopWordValue e (s :: reduceWord xs) :=
      cancelPathIso e liftedPath
    let pushedIso : loopWordValue e (s :: reduceWord xs) ≅ loopWordValue e (pushLetter s (reduceWord xs)) :=
      cancelPathIso e pushPath
    have transported :
        cancelPathIso e (xs := s :: xs) (ys := reduceWord (s :: xs)) normalizedPath =
          cancelPathIso e (liftedPath.append pushPath) ≪≫ endpoint :=
      transport endpointEq (liftedPath.append pushPath)
    have appended : cancelPathIso e (liftedPath.append pushPath) ≪≫ endpoint =
        (liftedIso ≪≫ pushedIso) ≪≫ endpoint :=
      congrArg (fun i => i ≪≫ endpoint) (cancelPathIso_append e liftedPath pushPath)
    have lifted : liftedIso = whisker (normalizeWord e xs) :=
      Eq.trans (cancelPathIso_prependLetter e s tailPath) (congrArg whisker ih)
    have pushed : pushedIso = pushIso := cancelPathIso_pushPath e s (reduceWord xs)
    have composed : liftedIso ≪≫ pushedIso ≪≫ endpoint =
        whisker (normalizeWord e xs) ≪≫ pushIso ≪≫ endpoint :=
      Eq.trans (congrArg (fun i => i ≪≫ pushedIso ≪≫ endpoint) lifted)
        (congrArg (fun i => whisker (normalizeWord e xs) ≪≫ i ≪≫ endpoint) pushed)
    exact Eq.trans transported
      (Eq.trans appended (Eq.trans (Iso.trans_assoc liftedIso pushedIso endpoint) composed))

/-- Normalization commutes with the full original cap composite of every reduction path. -/
theorem normalizeWord_path (e : a ≌ a) {xs ys : List Bool} (p : CancelPath xs ys) :
    normalizeWord e xs ≪≫ eqToIso (congrArg (loopWordValue e) p.reduceWord_eq) =
      cancelPathIso e p ≪≫ normalizeWord e ys := by
  induction p with
  | refl xs =>
    change normalizeWord e xs ≪≫ Iso.refl (loopWordValue e (reduceWord xs)) =
      Iso.refl (loopWordValue e xs) ≪≫ normalizeWord e xs
    simp only [Iso.trans_refl, Iso.refl_trans]
  | @cons xs ys zs t p ih =>
    let headEq := congrArg (loopWordValue e) t.reduceWord_eq
    let tailEq := congrArg (loopWordValue e) p.reduceWord_eq
    let headCast := eqToIso headEq
    let tailCast := eqToIso tailEq
    let step := cancelStepIso e t
    have transport : eqToIso (congrArg (loopWordValue e) (CancelPath.cons t p).reduceWord_eq) =
        headCast ≪≫ tailCast := (eqToIso_trans headEq tailEq).symm
    calc
      _ = normalizeWord e xs ≪≫ headCast ≪≫ tailCast :=
        congrArg (fun i => normalizeWord e xs ≪≫ i) transport
      _ = (normalizeWord e xs ≪≫ headCast) ≪≫ tailCast := (Iso.trans_assoc _ _ _).symm
      _ = (step ≪≫ normalizeWord e ys) ≪≫ tailCast :=
        congrArg (fun i => i ≪≫ tailCast) (normalizeWord_step e t)
      _ = step ≪≫ normalizeWord e ys ≪≫ tailCast := Iso.trans_assoc _ _ _
      _ = step ≪≫ cancelPathIso e p ≪≫ normalizeWord e zs := congrArg (fun i => step ≪≫ i) ih
      _ = _ := (Iso.trans_assoc step (cancelPathIso e p) (normalizeWord e zs)).symm

/-- Every actual cancellation composite is the canonical reduced-word comparison. -/
theorem cancelPathIso_eq_reducedWordComparison (e : a ≌ a) {xs ys : List Bool}
    (p : CancelPath xs ys) : cancelPathIso e p = reducedWordComparison e p.reduceWord_eq := by
  apply Iso.ext
  apply (cancel_mono (normalizeWord e ys).hom).mp
  simpa only [reducedWordComparison, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
    (congrArg Iso.hom (normalizeWord_path e p)).symm

/-- All cap reduction paths with the same endpoints agree as whole isomorphisms. -/
theorem cancelPathIso_unique (e : a ≌ a) {xs ys : List Bool} (p q : CancelPath xs ys) :
    cancelPathIso e p = cancelPathIso e q := by
  rw [cancelPathIso_eq_reducedWordComparison, cancelPathIso_eq_reducedWordComparison]

theorem reducedWordComparison_refl (e : a ≌ a) (xs : List Bool) :
    reducedWordComparison e (rfl : reduceWord xs = reduceWord xs) = Iso.refl (loopWordValue e xs) := by
  apply Iso.ext
  simp [reducedWordComparison]

/-- The descended comparisons satisfy full composition by cancellation of the same middle normalization. -/
theorem reducedWordComparison_trans (e : a ≌ a) {xs ys zs : List Bool}
    (h : reduceWord xs = reduceWord ys) (k : reduceWord ys = reduceWord zs) :
    reducedWordComparison e h ≪≫ reducedWordComparison e k = reducedWordComparison e (h.trans k) := by
  apply Iso.ext
  simp only [reducedWordComparison, Iso.trans_hom, Iso.symm_hom, eqToIso.hom,
    Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc]

/-- If `xs` is reduced, then for every cancellation path `p : CancelPath xs ys`, `cancelPathIso e p`
followed by the `eqToIso` along `ys = xs` (`p.eq_of_reduced h`) is the identity
`Iso.refl (loopWordValue e xs)`. -/
theorem cancelPathIso_of_reduced (e : a ≌ a) {xs ys : List Bool} (h : Reduced xs)
    (p : CancelPath xs ys) :
    cancelPathIso e p ≪≫ eqToIso (congrArg (loopWordValue e) (p.eq_of_reduced h).symm) =
      Iso.refl (loopWordValue e xs) := by
  cases p with
  | refl xs => simp [cancelPathIso]
  | cons t p => exact (h.no_cancelStep t).elim

/-- Normalization of an already reduced word retains the original identity isomorphism. -/
theorem normalizeWord_of_reduced (e : a ≌ a) {xs : List Bool} (h : Reduced xs) :
    normalizeWord e xs ≪≫ eqToIso (congrArg (loopWordValue e) h.reduceWord_eq) =
      Iso.refl (loopWordValue e xs) := by
  simpa only [cancelPathIso_normalizePath] using
    cancelPathIso_of_reduced e h (CancelPath.normalizePath xs)

end CategoryTheory.Bicategory.CoherentLoop
