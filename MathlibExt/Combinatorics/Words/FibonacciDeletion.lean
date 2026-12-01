/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.FibonacciLetterPositions
import MathlibExt.Combinatorics.Words.BinaryWordDeletion

/-!
# Relative position after deleting the first two Fibonacci letters

Deleting the initial `ab` removes one occurrence of each letter and shifts both position
functions by two. Thus, for every `n ≥ 1`, the relative position at `n` in the deleted
word is the relative position at `n + 1` in the Fibonacci word, namely `n + 1`.

## References

* Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in Binary
  Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 43, p. 21.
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
  have h₀ : f 0 = true := by decide
  have h₁ : f 1 = false := by decide
  obtain ⟨ha, hb, hr⟩ := fibonacciWord_letterPosition_diff
  have shift (α : Bool) : letterPosition (deletion f) α n + 2 =
      letterPosition f α (n + 1) := by
    let p : ℕ → Prop := fun i => f i = α
    let k := Nat.nth p n
    have hk : k = letterPosition f α (n + 1) := by simp [k, p, letterPosition]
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
      rw [deletion_of_head_ab h₀ h₁, letterPosition, ← htail]
      apply Nat.nth_count
      simpa only [Nat.sub_add_cancel hk₂] using hletter
    omega
  have hb' := congrArg (fun k : ℕ => (k : ℤ)) (shift false)
  have ha' := congrArg (fun k : ℕ => (k : ℤ)) (shift true)
  have hr' : relativePosition f (n + 1) = (n + 1 : ℕ) := hr (n + 1) (by omega)
  simp only [relativePosition] at hr' ⊢
  push_cast at hb' ha'
  omega

end MetaMathlibExt
