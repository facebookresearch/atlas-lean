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

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingWordReduction

/-!
# Actual crossing paths with cancellation, interchange and three-strand relations

Each path retains its literal source and target occurrence words and
every elementary adjacent crossing with its unchanged prefix and suffix.
The relations are precisely identity/concatenation congruences, inverse
cancellation, distant interchange and the three-strand braid region of
the original normal-form argument.

This is the literal word presentation needed to interpret the original
Gray crossing proof. No uniqueness of crossing paths or equality of
original free Gray three-cells is a defining relation.
-/

@[expose] public section

namespace CategoryTheory.Gurski.CrossingPaths

open CrossingWordReduction

/-- A finite chronological string of actual elementary crossings, retaining every original occurrence. -/
inductive Path : List Nat → List Nat → Type
  | nil (l : List Nat) : Path l l
  | cons {l m n : List Nat} (c : Crossing l m) (p : Path m n) : Path l n

/-- Concatenate the actual original crossing paths in source order. -/
def Path.comp {l m n : List Nat} : Path l m → Path m n → Path l n
  | .nil _, q => q
  | .cons c p, q => .cons c (p.comp q)

/-- The one-crossing path retains the exact original crossing and its endpoints. -/
def single {l m : List Nat} (c : Crossing l m) : Path l m := .cons c (.nil m)

/-- Concatenation keeps the original actual source path literally. -/
theorem Path.comp_nil {l m : List Nat} (p : Path l m) : p.comp (.nil m) = p := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [Path.comp, ih]

/-- Original path concatenation is literally associative. -/
theorem Path.comp_assoc {l m n k : List Nat} (p : Path l m) (q : Path m n) (r : Path n k) :
    (p.comp q).comp r = p.comp (q.comp r) := by
  induction p with
  | nil => rfl
  | cons c p ih => simp only [Path.comp, ih]

/-- Reverse an actual crossing word by the original opposite crossings in reverse order. -/
def Path.reverse {l m : List Nat} : Path l m → Path m l
  | .nil _ => .nil _
  | .cons c p => p.reverse.comp (single c.reverse)

/-- Prefix every original crossing while retaining its original occurrence labels. -/
def Crossing.prefix (p : List Nat) {l m : List Nat} : Crossing l m → Crossing (p ++ l) (p ++ m)
  | .swap p' q a b h => by
      simpa only [List.append_assoc] using Crossing.swap (p ++ p') q a b h

/-- The literal three-strand first path crosses ab, ac, then bc inside the same original context. -/
def braidLeft (p q : List Nat) (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Path (p ++ a :: b :: c :: q) (p ++ c :: b :: a :: q) :=
  .cons (.swap p (c :: q) a b hab)
    (.cons (by
        simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
          Crossing.swap (p ++ [b]) q a c hac)
      (.cons (.swap p (a :: q) b c hbc) (.nil _)))

/-- The opposite original three-strand path crosses bc, ac, then ab, with identical original endpoints. -/
def braidRight (p q : List Nat) (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Path (p ++ a :: b :: c :: q) (p ++ c :: b :: a :: q) :=
  .cons (by
      simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
        Crossing.swap (p ++ [a]) q b c hbc)
    (.cons (.swap p (b :: q) a c hac)
      (.cons (by
          simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
            Crossing.swap (p ++ [c]) q a b hab)
        (.nil _)))

/-- Two distant original crossings in their first chronological order. -/
def distantLeft (p q r : List Nat) (a b c d : Nat) (hab : a ≠ b) (hcd : c ≠ d) :
    Path (p ++ a :: b :: (q ++ c :: d :: r)) (p ++ b :: a :: (q ++ d :: c :: r)) :=
  .cons (.swap p (q ++ c :: d :: r) a b hab)
    (.cons (by
        simpa only [List.append_assoc, List.cons_append] using
          Crossing.swap (p ++ b :: a :: q) r c d hcd)
      (.nil _))

/-- The opposite order of the same two distant original crossings. -/
def distantRight (p q r : List Nat) (a b c d : Nat) (hab : a ≠ b) (hcd : c ≠ d) :
    Path (p ++ a :: b :: (q ++ c :: d :: r)) (p ++ b :: a :: (q ++ d :: c :: r)) :=
  .cons (by
      simpa only [List.append_assoc, List.cons_append] using
        Crossing.swap (p ++ a :: b :: q) r c d hcd)
    (.cons (.swap p (q ++ d :: c :: r) a b hab) (.nil _))

/-- The actual local crossing presentation; no all-parallel-path equality constructor is included. -/
inductive Rel : ∀ {l m : List Nat}, Path l m → Path l m → Prop
  | refl {l m : List Nat} (p : Path l m) : Rel p p
  | symm {l m : List Nat} {p q : Path l m} : Rel p q → Rel q p
  | trans {l m : List Nat} {p q r : Path l m} : Rel p q → Rel q r → Rel p r
  | comp_left {l m n : List Nat} {p q : Path l m} (r : Path m n) :
      Rel p q → Rel (p.comp r) (q.comp r)
  | comp_right {l m n : List Nat} (p : Path l m) {q r : Path m n} :
      Rel q r → Rel (p.comp q) (p.comp r)
  | inverse {l m : List Nat} (c : Crossing l m) :
      Rel ((single c).comp (single c.reverse)) (.nil l)
  | distant (p q r : List Nat) (a b c d : Nat) (hab : a ≠ b) (hcd : c ≠ d) :
      Rel (distantLeft p q r a b c d hab hcd) (distantRight p q r a b c d hab hcd)
  | braid (p q : List Nat) (a b c : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      Rel (braidLeft p q a b c hab hac hbc) (braidRight p q a b c hab hac hbc)

/-- Reverse-direction cancellation is derived from the same opposite crossing, without adding a source relation. -/
theorem inverse_reverse {l m : List Nat} (c : Crossing l m) :
    Rel ((single c.reverse).comp (single c)) (.nil m) := by
  simpa only [Crossing.reverse_reverse] using Rel.inverse c.reverse

/-- Complete path inverse cancellation follows only from the actual elementary inverse relation. -/
theorem Path.comp_reverse {l m : List Nat} (p : Path l m) : Rel (p.comp p.reverse) (.nil l) := by
  induction p with
  | nil => exact .refl _
  | cons c p ih =>
    change Rel ((single c).comp (p.comp (p.reverse.comp (single c.reverse)))) (.nil _)
    rw [← Path.comp_assoc p p.reverse (single c.reverse)]
    exact .trans (.comp_right (single c) (.comp_left (single c.reverse) ih)) (Rel.inverse c)

end CategoryTheory.Gurski.CrossingPaths

#print axioms CategoryTheory.Gurski.CrossingPaths.Path.comp_reverse
#print axioms CategoryTheory.Gurski.CrossingPaths.inverse_reverse
