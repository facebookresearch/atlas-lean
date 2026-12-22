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

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingPaths

/-!
# The actual local peaks of source crossing reduction

A recursive adjacent-swap constructor records exactly the original prefix
position of each crossing. Two decreasing crossings with a common source
are either the same first pair, disjoint pairs, or the overlapping pair in
a descending three-occurrence word. Their local joins are the literal
distant interchange square or the literal three-strand braid region.

The local diamond here concerns actual occurrence words. Equality of
complete crossing paths modulo those regions and interpretation in the
original free Gray carrier remain subsequent normal-form steps.
-/

@[expose] public section

namespace CategoryTheory.Gurski.CrossingCriticalPairs

open CrossingWordReduction

/-- An actual adjacent source swap, recorded recursively by its unchanged original prefix. -/
inductive Swap : List Nat → List Nat → Type
  | head (a b : Nat) (q : List Nat) (h : a ≠ b) : Swap (a :: b :: q) (b :: a :: q)
  | tail (a : Nat) {l m : List Nat} (s : Swap l m) : Swap (a :: l) (a :: m)

/-- Each recursive swap is the same literal source crossing with its full original context. -/
def Swap.crossing {l m : List Nat} : Swap l m → Crossing l m
  | .head a b q h => .swap [] q a b h
  | .tail a s => CrossingPaths.Crossing.prefix [a] s.crossing

/-- Decreasing swaps retain their actual raw source constructor and original label inequality. -/
inductive Decreases : ∀ {l m : List Nat}, Swap l m → Prop
  | head (a b : Nat) (q : List Nat) (h : b < a) : Decreases (.head a b q (Nat.ne_of_gt h))
  | tail (a : Nat) {l m : List Nat} {s : Swap l m} : Decreases s → Decreases (.tail a s)

/-- Recursive source decreases are exactly actual label-decreasing crossing reductions. -/
theorem Swap.reduction {l m : List Nat} (s : Swap l m) (h : Decreases s) : Reduction l m := by
  induction h with
  | head a b q h => exact Reduction.swap [] q a b h
  | tail a h ih => simpa only [List.singleton_append] using ih.prefix [a]

/-- A recursive source decreasing swap at the head retains its exact ordered pair. -/
def headSwap (a b : Nat) (q : List Nat) (h : b < a) : Swap (a :: b :: q) (b :: a :: q) :=
  .head a b q (Nat.ne_of_gt h)

/-- The source head swap has its actual label-decreasing witness. -/
theorem headSwap_decreases (a b : Nat) (q : List Nat) (h : b < a) : Decreases (headSwap a b q h) :=
  .head a b q h

/-- Every actual recursive source decrease strictly lowers the literal inversion number. -/
theorem Swap.inversions_lt {l m : List Nat} (s : Swap l m) (h : Decreases s) : inversions m < inversions l :=
  (s.reduction h).inversions_lt

/-- Prefixing a whole decreasing path preserves the exact original source occurrence. -/
theorem reductionPath_prefix (a : Nat) {l m : List Nat} (p : Relation.ReflTransGen Reduction l m) :
    Relation.ReflTransGen Reduction (a :: l) (a :: m) := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (by simpa only [List.singleton_append] using h.prefix [a])

/-- A head crossing and a later disjoint crossing give the actual two-step distant interchange join. -/
theorem disjoint_head_join (a b : Nat) {l m : List Nat} (s : Swap l m) (h : Decreases s) (hab : b < a) :
    ∃ z, Relation.ReflTransGen Reduction (b :: a :: l) z ∧
      Relation.ReflTransGen Reduction (a :: b :: m) z := by
  refine ⟨b :: a :: m, ?_, ?_⟩
  · exact reductionPath_prefix b (reductionPath_prefix a (.single (s.reduction h)))
  · exact .single (Reduction.swap [] m a b hab)

/-- Overlapping head crossings give the actual three-strand join, with the original a,b,c labels retained. -/
theorem overlapping_head_join (a b c : Nat) (q : List Nat) (hab : b < a) (hbc : c < b) :
    ∃ z, Relation.ReflTransGen Reduction (b :: a :: c :: q) z ∧
      Relation.ReflTransGen Reduction (a :: c :: b :: q) z := by
  have hac : c < a := Nat.lt_trans hbc hab
  refine ⟨c :: b :: a :: q, ?_, ?_⟩
  · have h₁ : Reduction (b :: a :: c :: q) (b :: c :: a :: q) := by
      simpa only [List.singleton_append, List.nil_append] using (Reduction.swap [] q a c hac).prefix [b]
    exact (Relation.ReflTransGen.single (Reduction.swap [] (a :: q) b c hbc)).head h₁
  · have h₂ : Reduction (c :: a :: b :: q) (c :: b :: a :: q) := by
      simpa only [List.singleton_append, List.nil_append] using (Reduction.swap [] q a b hab).prefix [c]
    exact (Relation.ReflTransGen.single h₂).head (Reduction.swap [] (b :: q) a c hac)

/-- Every pair of actual decreasing recursive source crossings has a literal common lower source word. -/
theorem local_join {l m n : List Nat} (s : Swap l m) (t : Swap l n)
    (hs : Decreases s) (ht : Decreases t) :
    ∃ z, Relation.ReflTransGen Reduction m z ∧ Relation.ReflTransGen Reduction n z := by
  induction hs generalizing n with
  | head a b q hab =>
    cases ht with
    | head a b q hab' => exact ⟨b :: a :: q, .refl, .refl⟩
    | tail a ht =>
      cases ht with
      | head b c q hbc => exact overlapping_head_join a b c q hab hbc
      | tail b ht => exact disjoint_head_join a b _ ht hab
  | tail a hs ih =>
    cases ht with
    | head a b q hab =>
      cases hs with
      | head b c q hbc =>
        obtain ⟨z, hz₁, hz₂⟩ := overlapping_head_join a b c q hab hbc
        exact ⟨z, hz₂, hz₁⟩
      | tail b hs =>
        obtain ⟨z, hz₁, hz₂⟩ := disjoint_head_join a b _ hs hab
        exact ⟨z, hz₂, hz₁⟩
    | tail a ht =>
      obtain ⟨z, hz₁, hz₂⟩ := ih _ ht
      exact ⟨a :: z, reductionPath_prefix a hz₁, reductionPath_prefix a hz₂⟩

end CategoryTheory.Gurski.CrossingCriticalPairs

#print axioms CategoryTheory.Gurski.CrossingCriticalPairs.local_join
#print axioms CategoryTheory.Gurski.CrossingCriticalPairs.overlapping_head_join
