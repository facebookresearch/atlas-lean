/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RelativePositionBinaryWords
import MathlibExt.Combinatorics.Words.BalancedPrefixPositions
import MathlibExt.Combinatorics.Words.BinaryWordDeletion
import MathlibExt.Combinatorics.Words.PisaRelativePosition
import MathlibExt.Combinatorics.RelativePositionBinaryWordsRelativePositionEventuallyEqLinear
import Mathlib.Data.Stream.Init
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Exactly linear relative positions in binary words

The two periodic runs differ by a translation of the occurrence set. For the Pisa words,
specialize the position formula to a one-letter image of `b`. When the substitution starts
with `ab`, deleting the first letter of each kind removes exactly that balanced prefix.
See [Coons, Ramsey and Strungaru, Theorem 64, p. 31](https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=31).
-/

namespace MetaMathlibExt

private lemma periodic_run (j : ℕ) (hj : 1 ≤ j) (n : ℕ) :
    relativePosition (fun i ↦ decide (i % (2 * j) < j)) n = j := by
  let w (i : ℕ) := decide (i % (2 * j) < j)
  have shift : (fun i ↦ w (i + j) = false) = (fun i ↦ w i = true) := by
    funext i; apply propext
    simp only [w, decide_eq_false_iff_not, decide_eq_true_eq, not_lt]
    rw [← Nat.mod_add_mod i (2 * j) j]
    have hi := Nat.mod_lt i (show 0 < 2 * j by omega)
    by_cases h : i % (2 * j) < j
    · rw [Nat.mod_eq_of_lt (by omega : i % (2 * j) + j < 2 * j)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega : 2 * j ≤ i % (2 * j) + j), Nat.mod_eq_of_lt (by omega)]
      omega
  have inf : (Set.ofPred fun i ↦ w i = false).Infinite := by
    apply Set.infinite_of_forall_exists_gt; intro N
    refine ⟨j + (2 * j) * (N + 1), ?_, ?_⟩
    · change decide (_ < _) = false
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : j < 2 * j)]
    · have := Nat.le_mul_of_pos_left (N + 1) (by omega : 0 < 2 * j); omega
  have nonzero : Nat.nth (fun i ↦ w i = false) (n - 1) ≠ 0 := by
    intro he; have hm := Nat.nth_mem_of_infinite inf (n - 1); rw [he] at hm
    simp [w, show 0 < j by omega] at hm
  have h := Nat.nth_add (p := fun i ↦ w i = false) (m := j) (fun i hi ↦ by
    simp [w, Nat.mod_eq_of_lt (by omega : i < 2 * j), hi]) nonzero
  rw [shift] at h
  change (Nat.nth (fun i ↦ w i = false) (n - 1) : ℤ) - Nat.nth (fun i ↦ w i = true) (n - 1) = j
  omega

private abbrev pisaOne (k j : ℕ) := fun x : Bool ↦ if x then
  List.replicate (k - j) true ++ [false] ++ List.replicate j true else List.replicate 1 true

private lemma pisa_linear (k j : ℕ) (hj : j < k) {w : ℕ → Bool}
    (hw : IsSubstitutionImage (pisaOne k j) w w) (h₀ : w 0 = true) (n : ℕ) (hn : 1 ≤ n) :
    relativePosition w n = (k : ℤ) * n - j := by
  have h := pisa_relativePosition_of_letterPosition_b (k - j) j 1 (by omega) le_rfl hw h₀ n hn
  have hkj : ((k - j : ℕ) : ℚ) = (k : ℚ) - j := Nat.cast_sub (by omega)
  norm_num [hkj] at h
  exact_mod_cast (show (relativePosition w n : ℚ) = k * n - j by linear_combination h)

/-- **Words with linear relative position function.** For integers $k, l, m \ge 0$ write
$\sigma_{k,l,m}$ for the substitution $a \mapsto a^k b a^l$, $b \mapsto a^m$, and for a binary
word $v$ let $r_v(n) = p_{b,v}(n) - p_{a,v}(n)$, where $p_{\alpha,v}(n)$ is the position (counted
from $0$) of the $n$-th occurrence of the letter $\alpha$ in $v$.
(a) For every $j \ge 1$, the word $v = (a^j b^j)^\omega$ has $r_v(n) = j$ for all $n \ge 1$.
(b) For integers $0 \le j < k$, every fixed point $w$ of $\sigma_{k-j,j,1}$ that starts with $a$
has $r_w(n) = kn - j$ for all $n \ge 1$.
(c) For every $k \ge 1$, if $w$ is a fixed point of $\sigma_{1,k-1,1}$ that starts with $a$ and
$D(w)$ is the word $w$ with its first $a$ and its first $b$ deleted, then $r_{D(w)}(n) = kn + 1$
for all $n \ge 1$.

The paper writes $k \ge 0$ in (c), but $\sigma_{1,k-1,1}$ needs $k \ge 1$.

Source: Michael Coons, Christopher Ramsey and Nicolae Strungaru, *Relative Position in
Binary Substitutions*, Journal of Integer Sequences 28 (2025), Article 25.1.5, Theorem 64
(`jis-2025-25.1.5-thm-64`). -/
public theorem linear_relativePosition_examples :
    (∀ j, 1 ≤ j → ∀ n, 1 ≤ n →
        relativePosition (fun i => decide (i % (2 * j) < j)) n = j) ∧
      (∀ k j : ℕ, j + 1 ≤ k → ∀ w : ℕ → Bool,
        IsSubstitutionImage (fun x : Bool => if x then List.replicate (k - j) true ++ [false] ++
            List.replicate j true else List.replicate 1 true) w w → w 0 = true →
        ∀ n, 1 ≤ n → relativePosition w n = k * n - j) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ w : ℕ → Bool,
        IsSubstitutionImage (fun x : Bool => if x then List.replicate 1 true ++ [false] ++
            List.replicate (k - 1) true else List.replicate 1 true) w w → w 0 = true →
        ∀ n, 1 ≤ n → relativePosition (deletion w) n = k * n + 1 := by
  refine ⟨fun j hj n _ ↦ periodic_run j hj n, fun k j hj w hw h₀ n hn ↦
    pisa_linear k j hj hw h₀ n hn, ?_⟩
  intro k hk w hw h₀ n hn
  have e : k - (k - 1) = 1 := by omega
  have hw' : IsSubstitutionImage (pisaOne k (k - 1)) w w := by
    unfold pisaOne; rw [e]; exact hw
  have pos (s : ℕ) (hs : 1 ≤ s) := pisa_linear k (k - 1) (by omega) hw' h₀ s hs
  have inf : BothLettersInfinite w := by
    apply bothLettersInfinite_of_positive_positions _ w hw'
    · intro x; cases x <;> simp [pisaOne, e]
    · intro s hs; rw [pos s hs]
      have := le_mul_of_one_le_right (show (0 : ℤ) ≤ k by omega) (show (1 : ℤ) ≤ s by omega)
      omega
  have h₁ : w 1 = false := by
    have h := hw.2 1 1
    simpa [List.ofFn_succ, h₀] using h (by simp [List.ofFn_succ, h₀])
  have eqw : [true, false] ++ₛ deletion w = w := by
    rw [deletion_of_head_ab h₀ h₁]; funext i
    rcases i with _ | (_ | i)
    · exact h₀.symm
    · exact h₁.symm
    · rfl
  have shift := (letterPosition_prepend_equilibrious [true, false] (k := 1) rfl (by decide)
    (bothLettersInfinite_deletion inf) n hn).2.2
  rw [eqw, pos (n + 1) (by omega)] at shift
  push_cast at shift
  rw [← shift, Nat.cast_sub hk]; ring

end MetaMathlibExt
