/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Runtime moments under polynomial slowdown

Place one expensive input in each binary length shell. Its contribution to the mean time is
one, yet after squaring all running times the same input alone contributes exponentially much.
In contrast, a fractional runtime moment divided by input length is unchanged if the root index
is scaled along with the slowdown. These are statements about a runtime profile, not lower
bounds for a language under all possible algorithms.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
web draft, §15.2.1, the example before Definition 15.4 and equations (7)–(9), pp. 272–273,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
-/

@[expose] public section

namespace ComplexityTheory.LengthShellSlowdown

open Finset Filter
open scoped Topology

/-- **One exceptional runtime among the words of each width.**
At width $n$ index the $2^n$ binary strings by their unsigned values. The all-zero word has
cost $2^n$ and every other word costs $n$. Inputs have equal probability conditional on their
width, and leading zeros are part of a word's representation.

Source: Arora and Barak, 8 January 2007 draft, §15.2.1, p. 273,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives one exceptional input per
width; the all-zero representative is chosen here. -/
def time (n : ℕ) (x : Fin (2 ^ n)) : ℕ := if x.val = 0 then 2 ^ n else n

/-- **Conditional runtime moment.**
For a width-$n$ clock $T$ and a natural exponent $k$, average $T(x)^k$ over the $2^n$ binary
words of that width. This is a rational mean, not an average over an unspecified distribution
of input lengths.

Source: Arora and Barak, 8 January 2007 draft, §15.2.1, pp. 272–273,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The example uses the first moment and
the moment after a quadratic slowdown. The finite averaging operation is defined here. -/
def mean (n k : ℕ) (T : Fin (2 ^ n) → ℕ) : ℚ :=
  (∑ x, (T x : ℚ) ^ k) / 2 ^ n

/-- **All integer moments for the one-exception clock.**
At width $n$, the conditional $k$-th moment is the sum of $2^{nk}$ from the exceptional word
and $(2^n-1)n^k$ from the ordinary words, divided by $2^n$. In particular the original mean is
at most $n+1$. The ordinary words also contribute after every power slowdown.

Source: Arora and Barak, 8 January 2007 draft, §15.2.1, p. 273,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source bounds the first and second
moments; the exact finite sum for all natural powers is proved here. -/
theorem mean_eq (n k : ℕ) : mean n k (time n) =
    ((2 : ℚ) ^ (n*k) + (2 ^ n - 1) * (n : ℚ)^k) / 2 ^ n := by
  let z : Fin (2 ^ n) := ⟨0, by positivity⟩
  have h (i : Fin (2 ^ n)) : i.val = 0 ↔ i = z := ⟨fun e ↦ Fin.ext e, fun e ↦ congrArg Fin.val e⟩
  have he : (univ.erase z).card + 1 = 2 ^ n := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  have hr : ((univ.erase z).card : ℚ) = 2 ^ n - 1 := by
    have hh : ((univ.erase z).card : ℚ) + 1 = 2 ^ n := by exact_mod_cast he
    linarith
  unfold mean; congr 1
  rw [← Finset.sum_erase_add _ _ (mem_univ z)]
  have hsum : ∑ i ∈ univ.erase z, (time n i : ℚ)^k = ∑ _i ∈ univ.erase z, (n : ℚ)^k := by
    apply sum_congr rfl; intro i hi
    simp [time, h, (mem_erase.mp hi).1]
  rw [hsum, sum_const, nsmul_eq_mul, hr]; simp [time,z,pow_mul, add_comm]

/-- **Quadratic slowdown destroys every polynomial bound on the conditional mean.**
For the one-exception clock the mean time at each width $n$ is at most $n+1$, whereas the mean
square is greater than $2^n$ for $n\ge1$. For any fixed real coefficient $C$ and natural degree
$d$, the mean square eventually exceeds $C n^d$. Thus a polynomial bound on the conditional
first moment is not invariant even under a quadratic change to the time scale.

Source: Arora and Barak, 8 January 2007 draft, §15.2.1, p. 273,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives the linear and
exponential bounds. Here the positive-width condition and the eventual polynomial comparison
are explicit. -/
theorem quadratic_separation :
    (∀ n, mean n 1 (time n) ≤ (n : ℚ) + 1) ∧
    (∀ n ≥ 1, (2 : ℚ)^n < mean n 2 (time n)) ∧
    ∀ (C : ℝ) (d : ℕ), ∀ᶠ n : ℕ in atTop, C * (n : ℝ)^d < (mean n 2 (time n) : ℝ) := by
  have lower (n : ℕ) (hn : 1 ≤ n) : (2 : ℚ)^n < mean n 2 (time n) := by
    rw [mean_eq, lt_div_iff₀ (by positivity), pow_mul]
    have hp : (1 : ℚ) < 2^n := one_lt_pow₀ (by norm_num) (by omega)
    have hprod : 0 < ((2 : ℚ)^n - 1) * (n : ℚ)^2 := by positivity
    nlinarith
  refine ⟨fun n ↦ ?_, lower, fun C d ↦ ?_⟩
  · rw [mean_eq, div_le_iff₀ (by positivity)]; simp only [Nat.mul_one,pow_one]; nlinarith
  · have h := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : 1 < (2 : ℝ)))
    have hc := (tendsto_const_nhds (x := C)).mul h
    have hlt := hc.eventually (gt_mem_nhds (by norm_num : C * 0 < 1))
    filter_upwards [hlt, eventually_ge_atTop 1] with n h₁ hn
    have h₂ : C * (n : ℝ)^d < 2 ^ n := by
      apply (div_lt_one (by positivity : (0:ℝ) < 2 ^ n)).mp
      simpa only [Pi.mul_apply, mul_div_assoc] using h₁
    exact h₂.trans (by exact_mod_cast lower n hn)

/-- **Slowdown invariance of normalized fractional runtime moments.**
For a nonnegative real runtime $t$, a length $l$, a real root index $c>0$ and an integer
slowdown power $k>0$, replacing $t$ by $t^k$ and $c$ by $ck$ leaves $t^{1/c}/l$ unchanged.
This is a pointwise equality, so it holds before taking any weighted average over inputs.

Source: Arora and Barak, 8 January 2007 draft, Definition 15.4 and discussion, p. 273,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source explains this invariance for
squaring runtimes and doubling the root index; the displayed identity allows every positive
integer power. -/
theorem root_slowdown {t c : ℝ} (ht : 0 ≤ t) (hc : 0 < c) (l : ℕ) {k : ℕ} (hk : 0 < k) :
    (t ^ k) ^ (1 / (c*k)) / (l : ℝ) = t ^ (1 / c) / l := by
  rw [← Real.rpow_natCast_mul ht]; congr 2; field_simp

/-- **Tail guarantee from a finite normalized runtime moment.**
On a discrete input space with positive lengths $l(x)$, probabilities $p(x)$ and nonnegative
runtimes $t(x)$, suppose the sum of $p(x)t(x)^{1/c}/l(x)$ is finite, for $c>0$. For every
$k>0$ the probability of $t(x)\ge k l(x)^c$ is at most that moment divided by $k^{1/c}$.
The inequality also holds for nonnegative weights not normalized to one.

Source: Arora and Barak, 8 January 2007 draft, Definition 15.4 and equations (8)–(9), p. 273,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This proves the source's tail estimate
with explicit summability and positive-length hypotheses. -/
theorem moment_tail {A : Type*} (p t : A → ℝ) (l : A → ℕ) (hp : ∀ x, 0 ≤ p x)
    (ht : ∀ x, 0 ≤ t x) (hl : ∀ x, 0 < l x) {c k : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hs : Summable fun x ↦ p x * (t x) ^ (1 / c) / l x) :
    (∑' x, if k * (l x : ℝ) ^ c ≤ t x then p x else 0) ≤
      (∑' x, p x * (t x) ^ (1 / c) / l x) / k ^ (1 / c) := by
  have hk' : 0 < k ^ (1 / c) := Real.rpow_pos_of_pos hk _
  let w (x : A) := if k * (l x : ℝ) ^ c ≤ t x then p x else 0
  have hle (x : A) : w x * k ^ (1 / c) ≤ p x * (t x) ^ (1 / c) / l x := by
    have hx : (0 : ℝ) < l x := by exact_mod_cast hl x
    unfold w; split
    · rename_i h
      have hb := Real.rpow_le_rpow (by positivity) h (show 0 ≤ 1 / c by positivity)
      rw [Real.mul_rpow hk.le (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le,
        mul_one_div_cancel hc.ne', Real.rpow_one] at hb
      rw [le_div_iff₀ hx, mul_assoc]; exact mul_le_mul_of_nonneg_left hb (hp x)
    · simp only [zero_mul]; positivity [hp x, ht x]
  have hw (x : A) : 0 ≤ w x := by unfold w; split <;> simp [hp]
  have hsw := Summable.of_nonneg_of_le (fun x ↦ mul_nonneg (hw x) hk'.le) hle hs
  apply (le_div_iff₀ hk').mpr
  exact (tsum_mul_right (a := k ^ (1 / c)) (f := w)).symm.le.trans (hsw.tsum_le_tsum hle hs)

end ComplexityTheory.LengthShellSlowdown
