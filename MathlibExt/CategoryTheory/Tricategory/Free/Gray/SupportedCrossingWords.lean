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

public import MathlibExt.CategoryTheory.Tricategory.Algebraic.Coherence.CrossingPathCoherence

/-!
# Original occurrence order and strand-supported crossing reductions

Occurrences have independent natural-number identifiers and fixed
original strand positions. Coincident source cell labels do not merge
occurrences. The order on each original strand is the order of its
occurrence identifiers. Supported words preserve that order; elementary
crossings swap only different strands in the actual prefix/suffix.

Every decreasing adjacent inversion in a supported word is a real
different-strand crossing. Reduction preserves the source strand orders
and the original occurrence multiset. The following actual source
critical-region interpretation must retain those same supports before
using the literal normal-form coherence theorem.
-/

@[expose] public section

namespace CategoryTheory.Gurski.FreeGray.SupportedCrossingWords

open CrossingWordReduction CrossingCriticalPairs CrossingPathCoherence

/-- The fixed original strand of every distinct source occurrence. -/
abbrev Strand := Nat → Nat

/-- An original occurrence word retains the increasing order of cells on each fixed source strand. -/
def Ordered (strand : Strand) (l : List Nat) : Prop :=
  l.Pairwise (fun a b => strand a = strand b → a < b)

/-- A real source adjacent crossing changes only two occurrences on different original strands. -/
inductive Supported (strand : Strand) : ∀ {l m : List Nat}, Crossing l m → Prop
  | swap (p q : List Nat) (a b : Nat) (hab : a ≠ b) (hs : strand a ≠ strand b) :
      Supported strand (Crossing.swap p q a b hab)

private theorem ordered_tail (strand : Strand) (a : Nat) (l : List Nat)
    (h : Ordered strand (a :: l)) : Ordered strand l := h.tail

/-- The actual neighboring occurrence order on a fixed strand is read directly from its whole original word. -/
theorem ordered_pair (strand : Strand) (p q : List Nat) (a b : Nat)
    (h : Ordered strand (p ++ a :: b :: q)) : strand a = strand b → a < b := by
  induction p with
  | nil => exact (List.pairwise_cons.mp h).1 b (by simp)
  | cons c p ih => exact ih (ordered_tail strand c _ h)

/-- A decreasing original neighboring inversion cannot be on the same source strand. -/
theorem inversion_different_strands (strand : Strand) (p q : List Nat) (a b : Nat)
    (h : Ordered strand (p ++ a :: b :: q)) (hba : b < a) : strand a ≠ strand b := by
  intro hs
  exact (Nat.lt_asymm hba) (ordered_pair strand p q a b h hs)

/-- Swapping different-strand source occurrences preserves every actual per-strand order. -/
theorem ordered_swap (strand : Strand) (p q : List Nat) (a b : Nat)
    (h : Ordered strand (p ++ a :: b :: q)) (hs : strand a ≠ strand b) :
    Ordered strand (p ++ b :: a :: q) := by
  induction p with
  | nil =>
    obtain ⟨ha, hbq⟩ := List.pairwise_cons.mp h
    obtain ⟨hb, hq⟩ := List.pairwise_cons.mp hbq
    apply List.Pairwise.cons
    · intro c hc hbc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact False.elim (hs hbc.symm)
      · exact hb c hc hbc
    · apply List.Pairwise.cons
      · intro c hc hac
        exact ha c (List.mem_cons_of_mem _ hc) hac
      · exact hq
  | cons c p ih =>
    obtain ⟨hc, ht⟩ := List.pairwise_cons.mp h
    apply List.Pairwise.cons
    · intro d hd hcd
      have hp : (p ++ b :: a :: q).Perm (p ++ a :: b :: q) :=
        (List.Perm.swap a b q).append_left p
      exact hc d (hp.mem_iff.mp hd) hcd
    · exact ih ht

/-- Every actual supported source crossing preserves the original strand orders. -/
theorem Supported.ordered {strand : Strand} {l m : List Nat} {c : Crossing l m}
    (hc : Supported strand c) (hl : Ordered strand l) : Ordered strand m := by
  cases hc with
  | swap p q a b hab hs => exact ordered_swap strand p q a b hl hs

/-- The opposite actual crossing retains the same original strand supports. -/
theorem Supported.reverse {strand : Strand} {l m : List Nat} {c : Crossing l m}
    (h : Supported strand c) : Supported strand c.reverse := by
  cases h with
  | swap p q a b hab hs => exact .swap p q b a hab.symm hs.symm

/-- Decreasing original crossings on a supported word have genuine different-strand support. -/
theorem reduction_supported (strand : Strand) {l m : List Nat} (r : Reduction l m)
    (hl : Ordered strand l) :
    ∃ c : Crossing l m, Supported strand c ∧ Ordered strand m := by
  cases r with
  | swap p q a b hba =>
    have hs := inversion_different_strands strand p q a b hl hba
    exact ⟨.swap p q a b (Nat.ne_of_gt hba), .swap p q a b (Nat.ne_of_gt hba) hs,
      ordered_swap strand p q a b hl hs⟩

/-- Every original decreasing reduction step preserves the source strand order. -/
theorem reduction_ordered (strand : Strand) {l m : List Nat} (r : Reduction l m)
    (hl : Ordered strand l) : Ordered strand m := by
  obtain ⟨_, _, hm⟩ := reduction_supported strand r hl
  exact hm

/-- Whole actual decreasing source paths preserve every fixed original strand order. -/
theorem reductionPath_ordered (strand : Strand) {l m : List Nat}
    (r : Relation.ReflTransGen Reduction l m) (hl : Ordered strand l) : Ordered strand m := by
  induction r with
  | refl => exact hl
  | tail r step ih => exact reduction_ordered strand step ih

/-- The original sorted path is reached entirely through words retaining the original strand order. -/
theorem sortingPath_ordered (strand : Strand) (l : List Nat) (hl : Ordered strand l) :
    Ordered strand (sortedWord l) := reductionPath_ordered strand (sortingPath l).reachable hl

/-- Both actual decreasing overlaps cross three different source strands when the original word is supported. -/
theorem overlap_different_strands (strand : Strand) (p q : List Nat) (a b c : Nat)
    (h : Ordered strand (p ++ a :: b :: c :: q)) (hab : b < a) (hbc : c < b) :
    strand a ≠ strand b ∧ strand a ≠ strand c ∧ strand b ≠ strand c := by
  have hsab := inversion_different_strands strand p (c :: q) a b h hab
  have h' := ordered_swap strand p (c :: q) a b h hsab
  have hsac := inversion_different_strands strand (p ++ [b]) q a c
    (by simpa only [List.append_assoc, List.singleton_append] using h') (Nat.lt_trans hbc hab)
  have hsbc : strand b ≠ strand c :=
    inversion_different_strands strand (p ++ [a]) q b c
      (by simpa only [List.append_assoc, List.singleton_append] using h) hbc
  exact ⟨hsab, hsac, hsbc⟩

/-- A finite original crossing path retaining the genuine different-strand support of every step. -/
inductive SupportedPath (strand : Strand) :
    ∀ {l m : List Nat}, CrossingPaths.Path l m → Prop
  | nil (l : List Nat) : SupportedPath strand (.nil l)
  | cons {l m n : List Nat} (c : Crossing l m) (t : CrossingPaths.Path m n) :
      Supported strand c → SupportedPath strand t → SupportedPath strand (.cons c t)

/-- Whole actual supported paths retain the fixed original per-strand order. -/
theorem SupportedPath.ordered {strand : Strand} {l m : List Nat} {t : CrossingPaths.Path l m}
    (ht : SupportedPath strand t) (hl : Ordered strand l) : Ordered strand m := by
  induction ht with
  | nil => exact hl
  | cons c t hc ht ih => exact ih (hc.ordered hl)

/-- Source path concatenation keeps support data on each actual step. -/
theorem SupportedPath.comp {strand : Strand} {l m n : List Nat}
    {s : CrossingPaths.Path l m} {t : CrossingPaths.Path m n}
    (hs : SupportedPath strand s) (ht : SupportedPath strand t) : SupportedPath strand (s.comp t) := by
  induction hs with
  | nil => exact ht
  | cons c s hc hs ih => exact .cons c _ hc (ih ht)

/-- Opposite source paths retain the same original two-strand support on each reverse crossing. -/
theorem SupportedPath.reverse {strand : Strand} {l m : List Nat}
    {t : CrossingPaths.Path l m} (ht : SupportedPath strand t) : SupportedPath strand t.reverse := by
  induction ht with
  | nil => exact .nil _
  | cons c t hc ht ih =>
    exact ih.comp (.cons c.reverse (.nil _) hc.reverse (.nil _))

private theorem mp_heq {α β : Sort _} (h : α = β) (a : α) : HEq (Eq.mp h a) a := by
  cases h
  rfl

private theorem supported_of_heq {strand : Strand} {l m l' m' : List Nat}
    {c : Crossing l m} {c' : Crossing l' m'} (hl : l = l') (hm : m = m')
    (hc : HEq c c') (h : Supported strand c) : Supported strand c' := by
  cases hl
  cases hm
  cases hc
  exact h

/-- Prefixing preserves the support of the same crossing after its native endpoint transport. -/
private theorem supported_prefix {strand : Strand} (p : List Nat)
    {l m : List Nat} {c : Crossing l m} (hc : Supported strand c) :
    Supported strand (CrossingPaths.Crossing.prefix p c) := by
  cases hc with
  | swap q r a b hab hs =>
    refine supported_of_heq (List.append_assoc p q (a :: b :: r))
      (List.append_assoc p q (b :: a :: r)) ?_ (Supported.swap (p ++ q) r a b hab hs)
    simp only [CrossingPaths.Crossing.prefix]
    exact (mp_heq _ _).symm

/-- Every decreasing recursive swap in a supported original word has actual different-strand support. -/
theorem decreases_supported (strand : Strand) {l m : List Nat} (s : Swap l m)
    (hs : Decreases s) (hl : Ordered strand l) : Supported strand s.crossing := by
  induction hs with
  | head a b q hab =>
    exact .swap [] q a b (Nat.ne_of_gt hab) (inversion_different_strands strand [] q a b hl hab)
  | tail a hs ih =>
    simpa only [Swap.crossing] using supported_prefix [a] (ih hl.tail)

/-- Every actual complete decreasing path preserves different-strand support at every original step. -/
theorem DownPath.supported (strand : Strand) {l m : List Nat} (t : DownPath l m)
    (hl : Ordered strand l) : SupportedPath strand t.toPath := by
  induction t with
  | nil => exact .nil _
  | cons s hs t ih =>
    have hc := decreases_supported strand s hs hl
    exact .cons s.crossing _ hc (ih (hc.ordered hl))

/-- The actual selected sorting path is an admissible different-strand original source path. -/
theorem sortingPath_supported (strand : Strand) (l : List Nat) (hl : Ordered strand l) :
    SupportedPath strand (sortingPath l).toPath := DownPath.supported strand (sortingPath l) hl

end CategoryTheory.Gurski.FreeGray.SupportedCrossingWords

#print axioms CategoryTheory.Gurski.FreeGray.SupportedCrossingWords.reductionPath_ordered
#print axioms CategoryTheory.Gurski.FreeGray.SupportedCrossingWords.overlap_different_strands
