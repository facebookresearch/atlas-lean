/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.FibonacciLetterPositions
import MathlibExt.Combinatorics.InfiniteWord.FibonacciWordPrefix
import MathlibExt.Combinatorics.Words.BinaryWordDeletion
import Mathlib.Logic.Function.Iterate

/-!
# Relative position after deleting the first two Fibonacci letters

Deleting the initial `ab` removes one occurrence of each letter and shifts both position
functions by two. Thus, for every `n ≥ 1`, the relative position at `n` in the deleted
word is the relative position at `n + 1` in the Fibonacci word, namely `n + 1`.

For every `k`, after deleting the first `k` of each letter, the relative position is `n + k`
for sufficiently large `n`.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorems 43 and 44, p. 21.
  The proof uses the relative-position formula of Theorem 38(c), pp. 18–19.
  https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf
-/

namespace MetaMathlibExt

/-- **Relative position of the deleted Fibonacci word.** Let $f = abaababaabaab\cdots$ be the
Fibonacci word, the fixed point of $a \mapsto ab$, $b \mapsto a$. Let $D(f)$ be the word obtained
from $f$ by deleting its first $b$ and then the first $a$ of the result, and for an infinite
word $v$ over $\{a, b\}$ let $r_v(n) = p_b(n) - p_a(n)$, where $p_a(n)$ and $p_b(n)$ are the
positions of the $n$-th $a$ and the $n$-th $b$ in $v$. Then $r_{D(f)}(n) = n + 1$ for every
$n \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 43
(`jis-2025-25.1.5-thm-43`). -/
public theorem relativePosition_deletion_fibonacciWord (n : ℕ) (hn : 1 ≤ n) :
    relativePosition (deletion (fun i => !fibInf i)) n = n + 1 := by
  let f : ℕ → Bool := fun i => !fibInf i
  change relativePosition (deletion f) n = _
  have h₀ : f 0 = true := by
    have h := fibInf_agrees 4 0 (by rw [fibWord_four]; decide)
    rw [fibWord_four] at h
    simp [f, ← h]
  have h₁ : f 1 = false := by
    have h := fibInf_agrees 4 1 (by rw [fibWord_four]; decide)
    rw [fibWord_four] at h
    simp [f, ← h]
  obtain ⟨ha, hb, hr⟩ := fibonacciWord_letterPosition_diff
  have shift (α : Bool) : letterPosition (deletion f) α n + 2 =
      letterPosition f α (n + 1) := by
    let p : ℕ → Prop := fun i => f i = α
    let k := Nat.nth p n
    have hk : k = letterPosition f α (n + 1) := (letterPosition_succ f α n).symm
    have hk₀ : k ≠ 0 := by
      rw [hk]
      cases α
      · have h := hb n hn
        change letterPosition f false (n + 1) - letterPosition f false n = _ at h
        split at h <;> omega
      · have h := ha n hn
        change letterPosition f true (n + 1) - letterPosition f true n = _ at h
        split at h <;> omega
    have hletter : f k = α := Nat.nth_mem_of_ne_zero hk₀
    have hcount : Nat.count p k = n := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hk₀)
    have hhead : Nat.count p 2 = 1 := by
      cases α <;> simp [Nat.count_succ, p, h₀, h₁]
    have hk₂ : 2 ≤ k := by
      by_contra! h
      have hc := Nat.count_monotone p (show k + 1 ≤ 2 by omega)
      rw [Nat.count_succ, hcount, ite_eq_left hletter, hhead] at hc
      omega
    have htail : Nat.count (fun i => f (i + 2) = α) (k - 2) = n - 1 := by
      have hsplit := Nat.count_add' p (k - 2) 2
      rw [Nat.sub_add_cancel hk₂, hcount, hhead] at hsplit
      change n = Nat.count (fun i => f (i + 2) = α) (k - 2) + 1 at hsplit
      omega
    have hpos : letterPosition (deletion f) α n = k - 2 := by
      have he : n - 1 + 1 = n := by omega
      rw [deletion_of_head_ab h₀ h₁, ← he, letterPosition_succ, ← htail]
      apply Nat.nth_count
      simpa only [Nat.sub_add_cancel hk₂] using hletter
    omega
  have hb' := congrArg (fun k : ℕ => (k : ℤ)) (shift false)
  have ha' := congrArg (fun k : ℕ => (k : ℤ)) (shift true)
  have hr' : relativePosition f (n + 1) = (n + 1 : ℕ) := hr (n + 1) (by omega)
  simp only [relativePosition_eq_sub] at hr' ⊢
  push_cast at hb' ha'
  omega

/-- **Both letters occur infinitely often in the Fibonacci word.** In the encoding with `true`
for $a$ and `false` for $b$, neither letter has a last occurrence.

Source: Coons, Ramsey and Strungaru, [*Relative Position in Binary Substitutions*, Theorem 38(a–b), p. 18](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=18).
This follows from the positive successive gaps in `fibonacciWord_letterPosition_diff`. -/
public theorem bothLettersInfinite_fibonacci : BothLettersInfinite (fun i => !fibInf i) := by
  obtain ⟨ha, hb, _⟩ := fibonacciWord_letterPosition_diff
  refine bothLettersInfinite_iff.mpr fun b => ?_
  by_contra! h
  have hf : (Set.ofPred fun i => (!fibInf i) = b).Finite := h
  let n := hf.toFinset.card + 1
  have hzero : letterPosition (fun i => !fibInf i) b (n + 1) = 0 := by
    rw [letterPosition_succ, Nat.nth_of_card_le hf (by dsimp [n]; omega)]
  have hn : 1 ≤ n := by dsimp [n]; omega
  cases b
  · have hh := hb n hn
    change letterPosition (fun i => !fibInf i) false (n + 1) - _ = _ at hh
    rw [hzero] at hh
    split at hh <;> omega
  · have hh := ha n hn
    change letterPosition (fun i => !fibInf i) true (n + 1) - _ = _ at hh
    rw [hzero] at hh
    split at hh <;> omega

/-- **Relative position of iterated deletions of the Fibonacci word.** Let
$f = abaababaabaab\cdots$ be the Fibonacci word, the fixed point of $a \mapsto ab$,
$b \mapsto a$. Let $D$ be the operator on infinite words over $\{a, b\}$ that deletes the first
$b$ and then the first $a$ of the result, and for such a word $v$ let
$r_v(n) = p_b(n) - p_a(n)$, where $p_a(n)$ and $p_b(n)$ are the positions of the $n$-th $a$ and
the $n$-th $b$ in $v$. Then for every natural number $k$ there is an $N$ such that
$r_{D^k(f)}(n) = n + k$ for all $n > N$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 44
(`jis-2025-25.1.5-thm-44`). -/
public theorem relativePosition_deletion_iterate_fibonacciWord (k : ℕ) :
    ∃ N, ∀ n, N < n → relativePosition (deletion^[k] (fun i => !fibInf i)) n = n + k := by
  let f : ℕ → Bool := fun i => !fibInf i
  have hinf (j : ℕ) : BothLettersInfinite (deletion^[j] f) := by
    induction j with
    | zero => simpa only [Function.iterate_zero, id_eq] using bothLettersInfinite_fibonacci
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact bothLettersInfinite_deletion ih
  cases k with
  | zero =>
    exact ⟨0, fun n hn => by simpa using fibonacciWord_letterPosition_diff.2.2 n hn⟩
  | succ k =>
    induction k with
    | zero =>
      exact ⟨0, fun n hn => by simpa using relativePosition_deletion_fibonacciWord n hn⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨M, hM⟩ := relativePosition_deletion_eventually_eq (hinf (k + 1))
      refine ⟨max N M, fun n hn => ?_⟩
      rw [Function.iterate_succ_apply', hM n (lt_of_le_of_lt (le_max_right ..) hn),
        hN (n + 1) (by omega)]
      omega

end MetaMathlibExt
