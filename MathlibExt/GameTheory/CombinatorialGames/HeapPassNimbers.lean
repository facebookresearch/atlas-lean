/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-! # Nim heap values with nonterminal pass counters -/

@[expose] public section
namespace MathlibExt.GameTheory.HeapPassNimbers

/-- **One heap with shared passes.** A position consists of a pass count and a heap size,
in that order. A move either reduces the heap strictly while keeping all passes, or spends
exactly one pass while leaving a nonempty heap unchanged. Both players have the same moves;
the player making the last move wins. An empty heap is terminal even if passes remain.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.8, p. 16, permits shrinking a Nim
heap. The shared nonterminal pass rule is defined here. -/
def Move (p h q k : ℕ) := (q = p ∧ k < h) ∨ (p = q + 1 ∧ k = h ∧ 0 < h)

private def swap (h : ℕ) := if h=0 then 0 else if h % 2=1 then h + 1 else h - 1
private def code (p h : ℕ) := if p % 2=0 then h else swap h

private theorem spec (p h : ℕ) :
    (∀ q k, Move p h q k → code q k ≠ code p h) ∧
    ∀ n < code p h, ∃ q k, Move p h q k ∧ code q k=n := by
  have inv (x) : swap (swap x)=x := by
    by_cases z : x=0 <;> by_cases o : x % 2=1 <;> simp [swap, z, o] <;> grind
  have inj := Function.LeftInverse.injective inv
  constructor
  · rintro q k (⟨rfl, lt⟩|⟨rfl, rfl, pos⟩)
    · dsimp [code]; split_ifs <;> first | omega | exact fun eq => lt.ne (inj eq)
    · dsimp [code, swap]; split_ifs <;> omega
  · intro n lt; by_cases even : p % 2=0
    · have small : n<h := by simpa [code, even] using lt
      exact ⟨p, n, Or.inl ⟨rfl, small⟩, by simp [code, even]⟩
    · have odd : p=(p - 1) + 1 ∧ (p - 1) % 2=0 := by omega
      have val : n < swap h := by simpa [code, even] using lt
      by_cases reach : swap n < h
      · exact ⟨p, swap n, Or.inl ⟨rfl, reach⟩, by simp [code, even, inv]⟩
      · have e : n=h := by dsimp [swap] at val reach; split_ifs at * <;> omega
        have pos : 0<h := by by_contra! z; simp [show h=0 by omega, swap] at val
        exact ⟨p - 1, h, Or.inr ⟨odd.1, rfl, pos⟩, by simp [code, odd.2, e]⟩

/-- **Parity law and uniqueness for the pass-heap nimber.** For any finite pass count $p$
and heap $h$, the nimber is $h$ when $p$ is even. When $p$ is odd it is zero at the empty
heap; at positive sizes it exchanges $1$ with $2$, $3$ with $4$, and so on. Equivalently,
a proposed table is this table exactly when each position has no option carrying its own
number and every strictly smaller nonnegative number occurs at an option. This includes
zero passes and the option of taking the whole heap.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.8, p. 16, gives the ordinary heap
move. The nimber classification with a finite pass supply is proved here. -/
theorem characterize (G : ℕ → ℕ → ℕ) :
    (∀ p h, (∀ q k, Move p h q k → G q k ≠ G p h) ∧
      ∀ n < G p h, ∃ q k, Move p h q k ∧ G q k=n) ↔
      ∀ p h, G p h=
        (if p % 2=0 then h else if h=0 then 0 else if h % 2=1 then h + 1 else h - 1) := by
  change _ ↔ ∀ p h, G p h=code p h
  constructor
  · intro H p h
    have all (m : ℕ) : ∀ p h, p + h=m → G p h=code p h := by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro p h eq
        have recur q k (mv : Move p h q k) : G q k=code q k := by
          apply ih (q + k) _ q k rfl; rcases mv with ⟨rfl, z⟩|⟨rfl, rfl, z⟩ <;> omega
        rcases lt_trichotomy (G p h) (code p h) with small|same|big
        · obtain ⟨q, k, mv, v⟩ := (spec p h).2 _ small
          exact ((H p h).1 q k mv ((recur q k mv).trans v)).elim
        · exact same
        · obtain ⟨q, k, mv, v⟩ := (H p h).2 _ big
          exact ((spec p h).1 q k mv ((recur q k mv).symm.trans v)).elim
    exact all _ p h rfl
  · intro h p k; simp only [h]; exact spec p k

end MathlibExt.GameTheory.HeapPassNimbers
