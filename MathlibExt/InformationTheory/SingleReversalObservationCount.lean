/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-!
# Distinct one-reversal observations of a word

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan counts observations through
aligned Hamming errors. These are arbitrary-alphabet words with repeated symbols, not permutation
pattern classes, and the operation reverses a whole interval.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.SingleReversalObservationCount
open Finset
variable {A : Type*} [DecidableEq A]

/-- **Reverse one inclusive interval.** Outside $[a,b]$ the transmitted word is
unchanged; inside, position $i$ receives the symbol at $a+b-i$. Extending a finite word
to natural indices is harmless because all allowed endpoints lie within the finite word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. The source measures aligned Hamming
errors. Here one reversal can move several aligned symbols in a single operation. -/
def rev (x : ℕ → A) (a b i : ℕ) := if a ≤ i ∧ i ≤ b then x (a+b-i) else x i

omit [DecidableEq A] in
/-- **Canonical changed endpoints.** Every reversal either preserves the word or equals
one whose two endpoint symbols differ. In the latter case the endpoints are exactly the
first and last changed positions. Equal symbols at the two ends can be removed from the
interval without changing its result, including the adjacent and singleton cases.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan characterizes ambiguity using
common observations. The trimming criterion here concerns interval reversals of a word, including
repeated symbols. -/
theorem trim (x : ℕ → A) (a b : ℕ) (le : a ≤ b) :
    rev x a b=x ∨ ∃ u v,a ≤ u ∧ u<v ∧ v ≤ b ∧ x u ≠ x v ∧ rev x a b=rev x u v := by
  classical
  have aux (k : ℕ) : ∀ a b : ℕ,a ≤ b → b-a=k → rev x a b=x ∨
      ∃ u v,a ≤ u ∧ u<v ∧ v ≤ b ∧ x u ≠ x v ∧ rev x a b=rev x u v := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro a b ab len; by_cases ne : x a=x b
      · by_cases small : b ≤ a+1
        · left; funext i; dsimp [rev]; split_ifs with h
          · have z : i=a ∨ i=b := by omega
            rcases z with rfl|rfl <;> simp_all
          · rfl
        · have shrink : rev x a b=rev x (a+1) (b-1) := by
            funext i; dsimp [rev]; split_ifs with h h' h'
            · congr 1; omega
            · rcases (show i=a ∨ i=b by omega) with e|e
              · subst i; rw [show a+b-a=b by omega]; exact ne.symm
              · subst i; rw [show a+b-b=a by omega]; exact ne
            · omega
            · rfl
          rcases ih ((b-1)-(a+1)) (by omega) (a+1) (b-1) (by omega) rfl with same|⟨u,v,lo,lt,hi,d,e⟩
          · exact Or.inl (shrink.trans same)
          · exact Or.inr ⟨u,v,by omega,lt,by omega,d,shrink.trans e⟩
      · exact Or.inr ⟨a,b,le_rfl,by by_contra! h; exact ne (congrArg x (by omega)),le_rfl,ne,rfl⟩
  exact aux _ a b le rfl

open Classical in
/-- **Exact size of the one-reversal observation set.** For a word of length $n$,
count the unchanged word and all results of reversing one contiguous substring. There is
one changed word for each pair $a<b<n$ with unequal symbols, and no duplicate between
these canonical pairs. In particular, repetitions reduce the number of distinct outputs
without reducing the number of possible reversal scripts. The empty word has one outcome.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan uses ball size to quantify
possible received words. This counts an interval-reversal channel, not a Hamming ball or a
sorting distance on permutations. -/
theorem volume (x : ℕ → A) (n : ℕ) :
    let P := ((range n) ×ˢ (range n)).filter (fun p ↦ p.1 ≤ p.2)
    let D := P.filter (fun p ↦ x p.1 ≠ x p.2)
    (insert x (P.image (fun p ↦ rev x p.1 p.2))).card=1+D.card := by
  classical
  intro P D; let f := fun p : ℕ × ℕ ↦ rev x p.1 p.2
  have ends p (hp : p ∈ D) : f p p.1 ≠ x p.1 ∧ f p p.2 ≠ x p.2 := by
    have ⟨mem,ne⟩ := mem_filter.mp hp; have le := (mem_filter.mp mem).2
    simp [f,rev,le,ne,Ne.symm ne]
  have inside p i (h : f p i ≠ x i) : p.1 ≤ i ∧ i ≤ p.2 := by by_contra n; exact h (ite_eq_right n)
  have inj : Set.InjOn f (D : Set (ℕ × ℕ)) := by
    intro p hp q hq eq
    have h₁ := ends p hp; have h₂ := ends q hq
    have a := inside q p.1 (eq ▸ h₁.1); have b := inside q p.2 (eq ▸ h₁.2)
    have c := inside p q.1 (eq.symm ▸ h₂.1); have d := inside p q.2 (eq.symm ▸ h₂.2)
    exact Prod.ext (by omega) (by omega)
  have set : insert x (P.image f)=insert x (D.image f) := by
    ext y; simp only [mem_insert,mem_image]; constructor
    · rintro (rfl|⟨p,h,rfl⟩); · exact Or.inl rfl
      rcases trim x p.1 p.2 (mem_filter.mp h).2 with e|⟨u,v,lo,lt,hi,ne,e⟩
      · exact Or.inl e
      · have m := mem_product.mp (mem_filter.mp h).1
        have bn := mem_range.mp m.2
        exact Or.inr ⟨(u,v),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,lt.le⟩,ne⟩,e.symm⟩
    · rintro (rfl|⟨p,h,rfl⟩); · exact Or.inl rfl
      exact Or.inr ⟨p,(mem_filter.mp h).1,rfl⟩
  change (insert x (P.image f)).card=_
  rw [set,card_insert_of_notMem,card_image_of_injOn inj,add_comm]
  rintro h; obtain ⟨p,hp,e⟩ := mem_image.mp h; exact (ends p hp).1 (congrFun e _)

end MathlibExt.InformationTheory.SingleReversalObservationCount
