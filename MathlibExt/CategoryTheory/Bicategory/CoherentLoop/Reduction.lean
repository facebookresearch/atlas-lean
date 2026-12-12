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

public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Signed loop words and their canonical integer normal forms

The two letters denote one generator and its inverse. Cancellation and integer
winding are computed for every word. The combinatorial comparison is the pinned
free-group reduction and its isomorphism with the integers; no target action law
is an input to these definitions or proofs.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.CoherentLoop

namespace Reduction

/-- Prepend a letter, cancelling precisely an opposite first letter. -/
def pushLetter : Bool → List Bool → List Bool
  | false, true :: xs => xs
  | true, false :: xs => xs
  | s, xs => s :: xs

/-- The signed word in the standard one-generator free-group source. -/
def encodeWord (xs : List Bool) : List (Unit × Bool) := xs.map fun s => ((), s)

/-- The free reduction of a signed word in one generator (each letter `true` or `false` stands for
the generator or its inverse): adjacent opposite letters are cancelled until none remain, as
computed by `FreeGroup.reduce`. -/
def reduceWord (xs : List Bool) : List Bool := (FreeGroup.reduce (encodeWord xs)).map Prod.snd

@[simp] theorem reduceWord_nil : reduceWord [] = [] := rfl

/-- The pinned free-group cons law retains the original signed push and its actual orientation. -/
@[simp] theorem reduceWord_cons (s : Bool) (xs : List Bool) :
    reduceWord (s :: xs) = pushLetter s (reduceWord xs) := by
  simp only [reduceWord, encodeWord, List.map_cons, FreeGroup.reduce.cons]
  cases h : FreeGroup.reduce (List.map (fun s => ((), s)) xs) with
  | nil => cases s <;> rfl
  | cons t ts =>
    rcases t with ⟨⟨⟩, b⟩
    cases s <;> cases b <;> simp [pushLetter]

/-- A reduced word in one generator has equal adjacent signs. -/
def Reduced (xs : List Bool) : Prop := xs.IsChain Eq

theorem reduced_tail {s : Bool} {xs : List Bool} (h : Reduced (s :: xs)) : Reduced xs := by
  cases xs with
  | nil => simp [Reduced]
  | cons t ts => exact (List.isChain_cons_cons.mp h).2

theorem pushLetter_reduced (s : Bool) {xs : List Bool} (h : Reduced xs) :
    Reduced (pushLetter s xs) := by
  cases xs with
  | nil => cases s <;> simp [pushLetter, Reduced]
  | cons t ts =>
    cases s <;> cases t
    · exact List.isChain_cons_cons.mpr ⟨rfl, h⟩
    · exact reduced_tail h
    · exact reduced_tail h
    · exact List.isChain_cons_cons.mpr ⟨rfl, h⟩

theorem reduceWord_reduced (xs : List Bool) : Reduced (reduceWord xs) := by
  induction xs with
  | nil => simp only [reduceWord_nil, Reduced, List.isChain_nil]
  | cons s xs ih =>
    rw [reduceWord_cons]
    exact pushLetter_reduced s ih

/-- Opposite successive pushes undo one another on the computed normal words. -/
theorem pushLetter_not_pushLetter (s : Bool) {xs : List Bool} (h : Reduced xs) :
    pushLetter s (pushLetter (!s) xs) = xs := by
  cases xs with
  | nil => cases s <;> rfl
  | cons t ts =>
    by_cases ht : t = s
    · subst t
      cases ts with
      | nil => cases s <;> rfl
      | cons u us =>
        have hu : s = u := (List.isChain_cons_cons.mp h).1
        subst u
        cases s <;> rfl
    · have ht' : t = !s := by cases s <;> cases t <;> simp_all
      subst t
      cases s <;> rfl

theorem reduceWord_cancel (s : Bool) (xs : List Bool) :
    reduceWord (s :: (!s) :: xs) = reduceWord xs := by
  rw [reduceWord_cons, reduceWord_cons]
  exact pushLetter_not_pushLetter s (reduceWord_reduced xs)

@[simp] theorem encodeWord_snd (xs : List Bool) : (encodeWord xs).map Prod.snd = xs := by
  simp [encodeWord]

theorem encodeWord_snd_unit (xs : List (Unit × Bool)) : encodeWord (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨⟨⟩, s⟩
    simpa [encodeWord] using congrArg (List.cons ((), s)) ih

theorem encodeWord_injective : Function.Injective encodeWord := by
  intro xs ys h
  simpa only [encodeWord_snd] using congrArg (List.map Prod.snd) h

/-- The deterministic signed reduction is exactly the native free-group reduction. -/
theorem encodeWord_reduceWord (xs : List Bool) :
    encodeWord (reduceWord xs) = FreeGroup.reduce (encodeWord xs) := by
  exact encodeWord_snd_unit (FreeGroup.reduce (encodeWord xs))

/-- Integer winding through the same standard free-group isomorphism. -/
def wordInteger (xs : List Bool) : ℤ :=
  FreeGroup.freeGroupUnitEquivInt (FreeGroup.mk (encodeWord xs))

/-- The canonical reduced word representing an integer, with positive generator `true`. -/
def integerWord (n : ℤ) : List Bool := (FreeGroup.of () ^ n).toWord.map Prod.snd

theorem integerWord_formula (n : ℤ) :
    integerWord n = List.replicate n.natAbs (decide (0 ≤ n)) := by
  simp [integerWord, FreeGroup.toWord_of_zpow]

@[simp] theorem integerWord_zero : integerWord 0 = [] := by simp [integerWord_formula]

@[simp] theorem integerWord_one : integerWord 1 = [true] := by simp [integerWord_formula]

@[simp] theorem integerWord_neg_one : integerWord (-1) = [false] := by simp [integerWord_formula]

theorem wordInteger_reduceWord (xs : List Bool) :
    wordInteger (reduceWord xs) = wordInteger xs := by
  unfold wordInteger
  rw [encodeWord_reduceWord, FreeGroup.reduce.self]

theorem reduceWord_eq_integerWord (xs : List Bool) :
    reduceWord xs = integerWord (wordInteger xs) := by
  have h : FreeGroup.mk (encodeWord xs) = FreeGroup.of () ^ wordInteger xs :=
    (FreeGroup.freeGroupUnitEquivInt.left_inv (FreeGroup.mk (encodeWord xs))).symm
  calc
    reduceWord xs = (encodeWord (reduceWord xs)).map Prod.snd := (encodeWord_snd _).symm
    _ = (FreeGroup.reduce (encodeWord xs)).map Prod.snd := by rw [encodeWord_reduceWord]
    _ = (FreeGroup.mk (encodeWord xs)).toWord.map Prod.snd := by rw [FreeGroup.toWord_mk]
    _ = integerWord (wordInteger xs) := by rw [h]; rfl

@[simp] theorem wordInteger_integerWord (n : ℤ) : wordInteger (integerWord n) = n := by
  unfold wordInteger integerWord
  rw [encodeWord_snd_unit, FreeGroup.mk_toWord]
  exact FreeGroup.freeGroupUnitEquivInt.right_inv n

theorem reduceWord_integerWord (n : ℤ) : reduceWord (integerWord n) = integerWord n := by
  simpa only [wordInteger_integerWord] using reduceWord_eq_integerWord (integerWord n)

theorem integerWord_reduced (n : ℤ) : Reduced (integerWord n) := by
  rw [← reduceWord_integerWord n]
  exact reduceWord_reduced _

private theorem freeGroupUnitEquivInt_mul (g h : FreeGroup Unit) :
    FreeGroup.freeGroupUnitEquivInt (g * h) =
      FreeGroup.freeGroupUnitEquivInt g + FreeGroup.freeGroupUnitEquivInt h := by
  change FreeGroup.sum (FreeGroup.map (fun _ : Unit => (1 : ℤ)) (g * h)) =
    FreeGroup.sum (FreeGroup.map (fun _ : Unit => (1 : ℤ)) g) +
      FreeGroup.sum (FreeGroup.map (fun _ : Unit => (1 : ℤ)) h)
  rw [map_mul, FreeGroup.sum.map_mul]

theorem wordInteger_append (xs ys : List Bool) :
    wordInteger (xs ++ ys) = wordInteger xs + wordInteger ys := by
  unfold wordInteger
  rw [encodeWord, List.map_append, ← FreeGroup.mul_mk]
  exact freeGroupUnitEquivInt_mul _ _

theorem reduceWord_append_reduceWord (xs ys : List Bool) :
    reduceWord (reduceWord xs ++ reduceWord ys) = reduceWord (xs ++ ys) := by
  calc
    _ = integerWord (wordInteger (reduceWord xs) + wordInteger (reduceWord ys)) := by
      rw [reduceWord_eq_integerWord, wordInteger_append]
    _ = integerWord (wordInteger xs + wordInteger ys) := by
      rw [wordInteger_reduceWord, wordInteger_reduceWord]
    _ = _ := by rw [reduceWord_eq_integerWord, wordInteger_append]

theorem reduceWord_integerWord_append (m n : ℤ) :
    reduceWord (integerWord m ++ integerWord n) = integerWord (m + n) := by
  rw [reduceWord_eq_integerWord, wordInteger_append, wordInteger_integerWord, wordInteger_integerWord]

/-- Elementary cancellation with its actual position retained as data. -/
inductive CancelStep : List Bool → List Bool → Type
  | head (s : Bool) (xs : List Bool) : CancelStep (s :: (!s) :: xs) xs
  | cons (s : Bool) {xs ys : List Bool} (t : CancelStep xs ys) :
      CancelStep (s :: xs) (s :: ys)

theorem CancelStep.reduceWord_eq {xs ys : List Bool} (t : CancelStep xs ys) :
    reduceWord xs = reduceWord ys := by
  induction t with
  | head s xs => exact reduceWord_cancel s xs
  | cons s t ih => simpa only [reduceWord_cons] using congrArg (pushLetter s) ih

theorem CancelStep.length {xs ys : List Bool} (t : CancelStep xs ys) : xs.length = ys.length + 2 := by
  induction t with
  | head s xs => simp only [List.length_cons, Nat.add_assoc]
  | cons s t ih =>
    simpa only [List.length_cons, Nat.add_assoc, Nat.add_right_comm] using
      congrArg (fun n => n + 1) ih

theorem Reduced.no_cancelStep {xs ys : List Bool} (h : Reduced xs) (t : CancelStep xs ys) : False := by
  revert h
  induction t with
  | head s xs =>
    intro h
    have hs : s = !s := (List.isChain_cons_cons.mp h).1
    cases s <;> simp at hs
  | cons s t ih => intro h; exact ih (reduced_tail h)

theorem Reduced.reduceWord_eq {xs : List Bool} (h : Reduced xs) : reduceWord xs = xs := by
  revert h
  induction xs with
  | nil => intro h; rfl
  | cons s xs ih =>
    intro h
    rw [reduceWord_cons, ih (reduced_tail h)]
    cases xs with
    | nil => cases s <;> rfl
    | cons t ts =>
      have ht : s = t := (List.isChain_cons_cons.mp h).1
      subst t
      cases s <;> rfl

end Reduction

end CategoryTheory.Bicategory.CoherentLoop
