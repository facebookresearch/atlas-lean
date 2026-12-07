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

public import Mathlib.Data.List.Sort
public import Mathlib.Logic.Relation

/-!
# Literal elementary crossing words and their decreasing normal form

Occurrences of original generating two-cells have distinct natural-number
labels. An elementary crossing exchanges two neighboring occurrences in
their actual current word, retaining the entire unchanged prefix and suffix.
Orient crossings by their labels and count literal inversions. Every
decreasing crossing removes exactly one inversion, including crossings
inside an arbitrary original context.

This is the terminating word reduction used in Gurski's Theorem 10.2.2.
Equality of crossing paths still needs the actual distant interchange
square, three-strand hexagon and original Gray interpretation. None of
those equalities or original free three-thinness is assumed here.
-/

@[expose] public section

namespace CategoryTheory.Gurski.CrossingWordReduction

/-- Count original occurrences in a word whose label is smaller than a fixed occurrence. -/
def smaller (a : Nat) : List Nat → Nat
  | [] => 0
  | b :: l => (if b < a then 1 else 0) + smaller a l

/-- The literal inversion number of the whole original occurrence word. -/
def inversions : List Nat → Nat
  | [] => 0
  | a :: l => smaller a l + inversions l

/-- A crossing retains the actual prefix and suffix and exchanges just the two adjacent occurrences. -/
inductive Crossing : List Nat → List Nat → Type
  | swap (p q : List Nat) (a b : Nat) (hne : a ≠ b) :
      Crossing (p ++ a :: b :: q) (p ++ b :: a :: q)

/-- A decreasing crossing moves an inverted neighboring pair into source label order. -/
inductive Reduction : List Nat → List Nat → Prop
  | swap (p q : List Nat) (a b : Nat) (h : b < a) :
      Reduction (p ++ a :: b :: q) (p ++ b :: a :: q)

/-- The original actual elementary crossing has the opposite crossing on the identical two occurrences. -/
def Crossing.reverse {l m : List Nat} : Crossing l m → Crossing m l
  | .swap p q a b h => .swap p q b a h.symm

/-- Reversing twice changes no original crossing occurrence or context. -/
theorem Crossing.reverse_reverse {l m : List Nat} (c : Crossing l m) : c.reverse.reverse = c := by
  cases c
  rfl

/-- Every decreasing step is an actual elementary crossing of distinct source occurrences. -/
def Reduction.crossing {l m : List Nat} (r : Reduction l m) : Nonempty (Crossing l m) := by
  cases r with
  | swap p q a b h => exact ⟨.swap p q a b (Nat.ne_of_gt h)⟩

/-- Crossing keeps the whole original occurrence multiset and all unchanged positions. -/
theorem Crossing.perm {l m : List Nat} (c : Crossing l m) : l.Perm m := by
  cases c with
  | swap p q a b h => exact (List.Perm.swap b a q).append_left p

/-- Decreasing crossings preserve all original occurrence labels. -/
theorem Reduction.perm {l m : List Nat} (r : Reduction l m) : l.Perm m := by
  cases r with
  | swap p q a b h => exact (List.Perm.swap b a q).append_left p

/-- Prefixing a reduction preserves its actual elementary crossing positions and source label inequality. -/
theorem Reduction.prefix (p : List Nat) {l m : List Nat} (r : Reduction l m) :
    Reduction (p ++ l) (p ++ m) := by
  cases r with
  | swap p' q a b h =>
    simpa only [List.append_assoc] using Reduction.swap (p ++ p') q a b h

/-- Suffixing retains the same original adjacent pair and prefix. -/
theorem Reduction.suffix {l m : List Nat} (r : Reduction l m) (q : List Nat) :
    Reduction (l ++ q) (m ++ q) := by
  cases r with
  | swap p q' a b h =>
    simpa only [List.append_assoc, List.cons_append] using Reduction.swap p (q' ++ q) a b h

/-- An adjacent exchange retains the count relative to every other original occurrence. -/
theorem smaller_swap (a b c : Nat) (q : List Nat) :
    smaller c (a :: b :: q) = smaller c (b :: a :: q) := by
  simp only [smaller]
  omega

/-- This count is unchanged by the same exchange inside every original prefix context. -/
theorem smaller_context_swap (c a b : Nat) (p q : List Nat) :
    smaller c (p ++ a :: b :: q) = smaller c (p ++ b :: a :: q) := by
  induction p with
  | nil => exact smaller_swap a b c q
  | cons d p ih => simp only [List.cons_append, smaller, ih]

/-- A source inverted adjacent pair contributes exactly one more inversion than its ordered opposite. -/
theorem inversions_swap (a b : Nat) (q : List Nat) (h : b < a) :
    inversions (a :: b :: q) = inversions (b :: a :: q) + 1 := by
  have hn : ¬ a < b := Nat.not_lt_of_ge (Nat.le_of_lt h)
  simp only [inversions, smaller, h, hn, if_true, if_false]
  omega

/-- A literal decreasing crossing in any original context removes exactly one inversion. -/
theorem inversions_context_swap (a b : Nat) (p q : List Nat) (h : b < a) :
    inversions (p ++ a :: b :: q) = inversions (p ++ b :: a :: q) + 1 := by
  induction p with
  | nil => exact inversions_swap a b q h
  | cons c p ih =>
    simp only [List.cons_append, inversions, smaller_context_swap, ih]
    omega

/-- The original decreasing crossing relation strictly decreases the literal inversion measure. -/
theorem Reduction.inversions_lt {l m : List Nat} (r : Reduction l m) : inversions m < inversions l := by
  cases r with
  | swap p q a b h =>
    rw [inversions_context_swap a b p q h]
    exact Nat.lt_succ_self _

/-- Source crossing reduction terminates; the direction matches the original decreasing move. -/
theorem reduction_wellFounded : WellFounded (fun m l => Reduction l m) :=
  Subrelation.wf (fun {_ _} h => h.inversions_lt) (measure inversions).wf

/-- A complete decreasing path retains all original occurrence labels and their distinctness. -/
theorem reductionPath_perm {l m : List Nat} (r : Relation.ReflTransGen Reduction l m) : l.Perm m := by
  induction r with
  | refl => exact List.Perm.refl _
  | tail _ h ih => exact ih.trans h.perm

/-- No step erases or duplicates an original occurrence when the original word is distinct. -/
theorem reductionPath_nodup {l m : List Nat} (r : Relation.ReflTransGen Reduction l m) (hl : l.Nodup) :
    m.Nodup := (reductionPath_perm r).nodup_iff.mp hl

/-- Every original unsorted occurrence word contains a literal adjacent inverted pair in an actual context. -/
theorem exists_reduction (l : List Nat) (h : ¬ l.Pairwise (· ≤ ·)) : ∃ m, Reduction l m := by
  induction l with
  | nil => exact False.elim (h List.Pairwise.nil)
  | cons a l ih =>
    cases l with
    | nil => exact False.elim (h (by simp))
    | cons b l =>
      by_cases hab : a ≤ b
      · have ht : ¬ (b :: l).Pairwise (· ≤ ·) := by
          intro ht
          apply h
          refine List.Pairwise.cons ?_ ht
          intro c hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hab
          · exact Nat.le_trans hab (List.rel_of_pairwise_cons ht hc)
        obtain ⟨m, hm⟩ := ih ht
        exact ⟨a :: m, by simpa only [List.singleton_append] using hm.prefix [a]⟩
      · exact ⟨b :: a :: l, Reduction.swap [] l a b (Nat.lt_of_not_ge hab)⟩

/-- Every literal occurrence word reduces by actual decreasing crossings to a sorted word. -/
theorem exists_sorted_reduction (l : List Nat) :
    ∃ m, Relation.ReflTransGen Reduction l m ∧ m.Pairwise (· ≤ ·) := by
  induction l using reduction_wellFounded.induction with
  | h l ih =>
    by_cases hs : l.Pairwise (· ≤ ·)
    · exact ⟨l, .refl, hs⟩
    · obtain ⟨m, hm⟩ := exists_reduction l hs
      obtain ⟨k, hk, hks⟩ := ih m hm
      exact ⟨k, hk.head hm, hks⟩

/-- Sorted endpoints of two complete decreasing source paths are identical original occurrence words. -/
theorem sorted_endpoint_unique {l m n : List Nat}
    (r : Relation.ReflTransGen Reduction l m) (s : Relation.ReflTransGen Reduction l n)
    (hm : m.Pairwise (· ≤ ·)) (hn : n.Pairwise (· ≤ ·)) : m = n :=
  List.Perm.eq_of_sortedLE hm.sortedLE hn.sortedLE
    ((reductionPath_perm r).symm.trans (reductionPath_perm s))

/-- The source-label normal form is the actual sorted original occurrence word, with all labels retained. -/
noncomputable def normalForm (l : List Nat) : List Nat := Classical.choose (exists_sorted_reduction l)

/-- The normal form is reached by an actual decreasing crossing path of the original occurrences. -/
theorem normalForm_reachable (l : List Nat) : Relation.ReflTransGen Reduction l (normalForm l) :=
  (Classical.choose_spec (exists_sorted_reduction l)).1

/-- The normal-form endpoint is sorted in the original occurrence labels. -/
theorem normalForm_sorted (l : List Nat) : (normalForm l).Pairwise (· ≤ ·) :=
  (Classical.choose_spec (exists_sorted_reduction l)).2

/-- Normalization changes no original occurrence label, including labels with equal target values. -/
theorem normalForm_perm (l : List Nat) : l.Perm (normalForm l) :=
  reductionPath_perm (normalForm_reachable l)

/-- Distinct source occurrences remain distinct in the actual normal form. -/
theorem normalForm_nodup (l : List Nat) (h : l.Nodup) : (normalForm l).Nodup :=
  (normalForm_perm l).nodup_iff.mp h

/-- Every decreasing crossing has the same actual sorted endpoint as its source word. -/
theorem normalForm_reduction {l m : List Nat} (r : Reduction l m) : normalForm l = normalForm m :=
  sorted_endpoint_unique (normalForm_reachable l) ((normalForm_reachable m).head r)
    (normalForm_sorted l) (normalForm_sorted m)

/-- Two distant literal crossings form the first actual source interchange path. -/
theorem distant_left_path (p q r : List Nat) (a b c d : Nat) (hab : b < a) (hcd : d < c) :
    Relation.ReflTransGen Reduction (p ++ a :: b :: (q ++ c :: d :: r))
      (p ++ b :: a :: (q ++ d :: c :: r)) := by
  apply Relation.ReflTransGen.head (Reduction.swap p (q ++ c :: d :: r) a b hab)
  apply Relation.ReflTransGen.single
  simpa only [List.append_assoc, List.cons_append] using
    Reduction.swap (p ++ b :: a :: q) r c d hcd

/-- The opposite order of the same distant crossings reaches the identical original source word. -/
theorem distant_right_path (p q r : List Nat) (a b c d : Nat) (hab : b < a) (hcd : d < c) :
    Relation.ReflTransGen Reduction (p ++ a :: b :: (q ++ c :: d :: r))
      (p ++ b :: a :: (q ++ d :: c :: r)) := by
  have hfirst : Reduction (p ++ a :: b :: (q ++ c :: d :: r))
      (p ++ a :: b :: (q ++ d :: c :: r)) := by
    simpa only [List.append_assoc, List.cons_append] using
      Reduction.swap (p ++ a :: b :: q) r c d hcd
  exact (Relation.ReflTransGen.single (Reduction.swap p (q ++ d :: c :: r) a b hab)).head hfirst

/-- The first literal three-strand path switches the original descending abc word to cba. -/
theorem braid_left_path (p q : List Nat) (a b c : Nat) (hab : b < a) (hbc : c < b) :
    Relation.ReflTransGen Reduction (p ++ a :: b :: c :: q) (p ++ c :: b :: a :: q) := by
  have hac : c < a := Nat.lt_trans hbc hab
  have h₁ := Reduction.swap p (c :: q) a b hab
  have h₂ : Reduction (p ++ b :: a :: c :: q) (p ++ b :: c :: a :: q) := by
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
      Reduction.swap (p ++ [b]) q a c hac
  have h₃ := Reduction.swap p (a :: q) b c hbc
  exact ((Relation.ReflTransGen.single h₃).head h₂).head h₁

/-- The opposite literal three-strand path preserves all three original occurrence labels and reaches cba. -/
theorem braid_right_path (p q : List Nat) (a b c : Nat) (hab : b < a) (hbc : c < b) :
    Relation.ReflTransGen Reduction (p ++ a :: b :: c :: q) (p ++ c :: b :: a :: q) := by
  have hac : c < a := Nat.lt_trans hbc hab
  have h₁ : Reduction (p ++ a :: b :: c :: q) (p ++ a :: c :: b :: q) := by
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
      Reduction.swap (p ++ [a]) q b c hbc
  have h₂ := Reduction.swap p (b :: q) a c hac
  have h₃ : Reduction (p ++ c :: a :: b :: q) (p ++ c :: b :: a :: q) := by
    simpa only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] using
      Reduction.swap (p ++ [c]) q a b hab
  exact ((Relation.ReflTransGen.single h₃).head h₂).head h₁

end CategoryTheory.Gurski.CrossingWordReduction

#print axioms CategoryTheory.Gurski.CrossingWordReduction.inversions_context_swap
#print axioms CategoryTheory.Gurski.CrossingWordReduction.reduction_wellFounded
#print axioms CategoryTheory.Gurski.CrossingWordReduction.reductionPath_nodup
#print axioms CategoryTheory.Gurski.CrossingWordReduction.exists_sorted_reduction
#print axioms CategoryTheory.Gurski.CrossingWordReduction.sorted_endpoint_unique
#print axioms CategoryTheory.Gurski.CrossingWordReduction.braid_left_path
#print axioms CategoryTheory.Gurski.CrossingWordReduction.braid_right_path
