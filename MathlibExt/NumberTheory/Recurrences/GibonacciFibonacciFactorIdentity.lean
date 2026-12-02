/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Fib.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A two-sequence gibonacci identity with a Fibonacci factor

A gibonacci sequence is a function `G : ℤ → ℝ` with `G (j + 2) = G (j + 1) + G j` for every
integer `j`; its seeds `G 0` and `G 1` are arbitrary. Write `F_m` for the signed Fibonacci
number `Int.fib m`. For gibonacci sequences `G`, `H` and integers `r`, `s`, `k`,
`gibonacci_mul_add_neg_one_pow_eq_fib_mul` proves

`H_s G_(k+r) + (-1)^(r-1) H_(s-r) G_k = F_r (G_0 H_(k+s-1) + G_1 H_(k+s))`.

The four-index identity for the same sequences and integers `k`, `r`, `s`, `t` uses the shift `s`
and index `r + t` in this formula. Combining the forward and backward shift formulas for `H`
rewrites its sign-weighted term.

## Proof outline

* Two gibonacci sequences that agree at `0` and `1` agree everywhere, by induction upwards and
  downwards from `0`.
* Hence the addition formula `G_(m+n) = F_(n-1) G_m + F_n G_(m+1)` holds for all integers `m`,
  `n` (both sides are gibonacci sequences in `n`), and
  `(-1)^(r-1) H_(s-r) = F_r H_(s-1) - F_(r-1) H_s` holds for all integers `r`, `s` (both sides
  are gibonacci sequences in `r`).
* With `G_(k+r) = F_(r-1) G_k + F_r G_(k+1)`, the left side becomes
  `F_r (G_k H_(s-1) + G_(k+1) H_s)`. Expanding `H_(k+s-1)`, `H_(k+s)`, `G_k` and `G_(k+1)` by the
  addition formula shows that `G_0 H_(k+s-1) + G_1 H_(k+s)` is the same sum
  `G_k H_(s-1) + G_(k+1) H_s`.

For a gibonacci sequence `G` and any integer shifts `k`, `r`, the alternating binomial sum
of `F_(j+k)^3 G_(j+r)` of order `4n+1`, for `n : ℕ`, reduces to a first difference at `2n`
multiplied by `25^n`. The reduction iterates a six-point identity for the product.

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences 27
  (2024), Article 24.6.2, Propositions 20 and 21 (p. 32), Proposition 31, equation (131) (p. 38),
  and Propositions 35 and 36 (p. 41),
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf.
-/

@[expose] public section

namespace MetaMathlibExt

namespace gibonacci_mul_add_neg_one_pow_eq_fib_mul

/-- Two sequences with the gibonacci recurrence that agree at `0` and `1` agree everywhere. -/
private theorem eq_of_eq_zero_of_eq_one {u v : ℤ → ℝ}
    (hu : ∀ j : ℤ, u (j + 2) = u (j + 1) + u j) (hv : ∀ j : ℤ, v (j + 2) = v (j + 1) + v j)
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (n : ℤ) : u n = v n := by
  have key : ∀ n : ℤ, u n = v n ∧ u (n + 1) = v (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨h0, by simpa using h1⟩
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      rw [show (i : ℤ) + 1 + 1 = i + 2 by ring, hu, hv, ih.1, ih.2]
    | pred i ih =>
      refine ⟨?_, by simpa using ih.1⟩
      have hu' := hu (-(i : ℤ) - 1)
      have hv' := hv (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 2 = -(i : ℤ) + 1 by ring,
        show -(i : ℤ) - 1 + 1 = -(i : ℤ) by ring] at hu' hv'
      linarith [ih.1, ih.2]
  exact (key n).1

/-- The recurrence `F_(n+1) = F_n + F_(n-1)`, written with the indices `n + 2 - 1` and
`n + 1 - 1` that occur when `n ↦ F_(n-1)` is shifted. -/
private theorem fib_add_two_sub_one (n : ℤ) :
    Int.fib (n + 2 - 1) = Int.fib (n + 1 - 1) + Int.fib (n - 1) := by
  have h := Int.fib_add_two (n - 1)
  rw [show n - 1 + 2 = n + 2 - 1 by ring, show n - 1 + 1 = n + 1 - 1 by ring] at h
  rw [h, add_comm]

/-- The addition formula `G_(m+n) = F_(n-1) G_m + F_n G_(m+1)` for a gibonacci sequence. -/
private theorem add_eq {G : ℤ → ℝ} (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (m n : ℤ) :
    G (m + n) = (Int.fib (n - 1) : ℝ) * G m + (Int.fib n : ℝ) * G (m + 1) := by
  refine eq_of_eq_zero_of_eq_one (u := fun n => G (m + n))
    (v := fun n => (Int.fib (n - 1) : ℝ) * G m + (Int.fib n : ℝ) * G (m + 1)) ?_ ?_ ?_ ?_ n
  · intro j
    rw [show m + (j + 2) = m + j + 2 by ring, show m + (j + 1) = m + j + 1 by ring]
    exact hG (m + j)
  · intro j
    rw [fib_add_two_sub_one, Int.fib_add_two]
    push_cast
    ring
  · simp
  · simp

/-- The negative shift `(-1)^(r-1) H_(s-r) = F_r H_(s-1) - F_(r-1) H_s` for a gibonacci
sequence. -/
private theorem neg_one_zpow_mul_sub {H : ℤ → ℝ} (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j)
    (s r : ℤ) :
    (-1 : ℝ) ^ (r - 1) * H (s - r) =
      (Int.fib r : ℝ) * H (s - 1) - (Int.fib (r - 1) : ℝ) * H s := by
  refine eq_of_eq_zero_of_eq_one (u := fun r => (-1 : ℝ) ^ (r - 1) * H (s - r))
    (v := fun r => (Int.fib r : ℝ) * H (s - 1) - (Int.fib (r - 1) : ℝ) * H s) ?_ ?_ ?_ ?_ r
  · intro j
    have hrec := hH (s - (j + 2))
    rw [show s - (j + 2) + 2 = s - j by ring, show s - (j + 2) + 1 = s - (j + 1) by ring]
      at hrec
    have e2 : (-1 : ℝ) ^ (j + 2 - 1) = (-1) ^ (j - 1) := by
      rw [show j + 2 - 1 = (j - 1) + 2 by ring, zpow_add₀ (by norm_num)]
      norm_num
    have e1 : (-1 : ℝ) ^ (j + 1 - 1) = -(-1) ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by ring, zpow_add_one₀ (by norm_num)]
      ring
    rw [e2, e1]
    linear_combination -((-1 : ℝ) ^ (j - 1)) * hrec
  · intro j
    rw [fib_add_two_sub_one, Int.fib_add_two]
    push_cast
    ring
  · simp
  · simp

end gibonacci_mul_add_neg_one_pow_eq_fib_mul

open gibonacci_mul_add_neg_one_pow_eq_fib_mul in
/-- **Addition formula for gibonacci sequences.** Let $F_m$ denote the Fibonacci numbers,
extended to all integers $m$ by $F_{-m} = (-1)^{m+1} F_m$. If $G : \mathbb{Z} \to \mathbb{R}$
satisfies $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, then
$F_{k+1} G_{s+1} + F_k G_s = G_{k+s+1}$ for all integers $k$ and $s$.

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 20
(`jis-2024-24.6.2-prop-20`). -/
theorem fib_mul_gibonacci_add_eq_gibonacci
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (k s : ℤ) :
    (Int.fib (k + 1) : ℝ) * G (s + 1) + (Int.fib k : ℝ) * G s = G (k + s + 1) := by
  rw [add_comm (_ * _) (_ * _), ← add_comm s k, add_assoc]
  simpa using (add_eq hG s (k + 1)).symm

/-!
## Fibonacci-square denominators

For a real-valued sequence with the gibonacci recurrence at every integer index, the two
square-plus-one denominators at even indices factor by Cassini's identity. This gives the
ratio identity for all integer shifts, without a condition on the initial values.

## References

* Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of Integer Sequences
  27 (2024), Article 24.6.2, pp. 1–57, Proposition 46 (p. 47).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Adegoke/adegoke12.pdf
-/

/-- **Gibonacci identity with Fibonacci-square denominators.** Let $G : \mathbb{Z} \to \mathbb{R}$,
written $j \mapsto G_j$, satisfy $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $r$ and $k$,
$$
\frac{G_{r+2}}{F_{2k}^2 + 1} - \frac{G_r}{F_{2k+2}^2 + 1} =
\frac{G_{2k+r+3} + G_{2k+r+1}}{F_{2k+1} (F_{2k+1}^2 + 1)} - \frac{G_{r+1}}{F_{2k+1}^2 + 1}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 46
(`jis-2024-24.6.2-prop-46`). -/
public theorem gibonacci_div_fib_sq_add_one_identity
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (r k : ℤ) :
    G (r + 2) / ((Int.fib (2 * k) : ℝ) ^ 2 + 1) - G r / ((Int.fib (2 * k + 2) : ℝ) ^ 2 + 1) =
      (G (2 * k + r + 3) + G (2 * k + r + 1)) /
          ((Int.fib (2 * k + 1) : ℝ) * ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1)) -
        G (r + 1) / ((Int.fib (2 * k + 1) : ℝ) ^ 2 + 1) := by
  let a : ℝ := Int.fib (2 * k)
  let b : ℝ := Int.fib (2 * k + 1)
  let c : ℝ := Int.fib (2 * k + 2)
  have hc : c = a + b := by
    dsimp [a, b, c]
    exact_mod_cast Int.fib_add_two (2 * k)
  have hnext : (Int.fib (2 * k + 2 + 1) : ℝ) = b + c := by
    dsimp [b, c]
    have h := Int.fib_add_two (2 * k + 1)
    rw [show 2 * k + 1 + 2 = 2 * k + 2 + 1 by omega,
      show 2 * k + 1 + 1 = 2 * k + 2 by omega] at h
    exact_mod_cast h
  have hb : b ≠ 0 := by
    dsimp [b]
    exact_mod_cast (Int.fib_eq_zero.not.mpr (show 2 * k + 1 ≠ 0 by omega))
  -- Cassini at an even index, which may be negative.
  have hsign : (-1 : ℤ) ^ (2 * k).natAbs = 1 := by
    simp [Int.natAbs_mul, pow_mul]
  have hCassini : Int.fib (2 * k + 1) ^ 2 - Int.fib (2 * k) * Int.fib (2 * k + 2) = 1 := by
    simpa only [one_mul, mul_one, Int.fib_one, one_pow, hsign] using
      Int.fib_add_sq_sub_fib_mul_fib_add_two_mul (2 * k) 1
  have habc : b ^ 2 - a * c = 1 := by
    dsimp [a, b, c]
    exact_mod_cast hCassini
  have haFactor : a ^ 2 + 1 = b * (b - a) := by
    linear_combination -habc - a * hc
  have hcFactor : c ^ 2 + 1 = b * (b + c) := by
    linear_combination -habc + c * hc
  have hbFactor : b ^ 2 + 1 = (b - a) * (b + c) := by
    linear_combination -habc - b * hc
  have hFactors : (b - a) * (b + c) ≠ 0 := by
    rw [← hbFactor]
    exact ne_of_gt (by linarith only [sq_nonneg b])
  have hlo := fib_mul_gibonacci_add_eq_gibonacci G hG (2 * k) r
  have hhi := fib_mul_gibonacci_add_eq_gibonacci G hG (2 * k + 2) r
  rw [show 2 * k + 2 + r + 1 = 2 * k + r + 3 by omega, hnext] at hhi
  change b * G (r + 1) + a * G r = G (2 * k + r + 1) at hlo
  change (b + c) * G (r + 1) + c * G r = G (2 * k + r + 3) at hhi
  change G (r + 2) / (a ^ 2 + 1) - G r / (c ^ 2 + 1) =
    (G (2 * k + r + 3) + G (2 * k + r + 1)) / (b * (b ^ 2 + 1)) - G (r + 1) / (b ^ 2 + 1)
  rw [hG r, ← hhi, ← hlo, haFactor, hcFactor, hbFactor]
  field_simp [hb, (mul_ne_zero_iff.mp hFactors).1, (mul_ne_zero_iff.mp hFactors).2]
  ring

open gibonacci_mul_add_neg_one_pow_eq_fib_mul in
/-- **Two-sequence gibonacci identity with a Fibonacci factor.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $r$, $s$ and $k$,
$$
H_s G_{k+r} + (-1)^{r-1} H_{s-r} G_k = F_r (G_0 H_{k+s-1} + G_1 H_{k+s}).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 35
(`jis-2024-24.6.2-prop-35`). -/
theorem gibonacci_mul_add_neg_one_pow_eq_fib_mul
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (r s k : ℤ) :
    H s * G (k + r) + (-1 : ℝ) ^ (r - 1) * H (s - r) * G k =
      (Int.fib r : ℝ) * (G 0 * H (k + s - 1) + G 1 * H (k + s)) := by
  -- `G_(k+r) = F_(r-1) G_k + F_r G_(k+1)` and `(-1)^(r-1) H_(s-r) = F_r H_(s-1) - F_(r-1) H_s`.
  have hGkr := add_eq hG k r
  have hHsr := neg_one_zpow_mul_sub hH s r
  -- Expansions of `H_(k+s-1)`, `H_(k+s)`, `G_k` and `G_(k+1)` from the indices `s` and `0`.
  have hH1 : H (k + s - 1) = (Int.fib (k - 1) : ℝ) * H (s - 1) + (Int.fib k : ℝ) * H s := by
    have h := add_eq hH (s - 1) k
    rwa [show s - 1 + k = k + s - 1 by ring, sub_add_cancel] at h
  have hH2 : H (k + s) = (Int.fib (k - 1) : ℝ) * H s + (Int.fib k : ℝ) * H (s + 1) := by
    rw [add_comm]
    exact add_eq hH s k
  have hH3 : H (s + 1) = H s + H (s - 1) := by
    have h := hH (s - 1)
    rwa [show s - 1 + 2 = s + 1 by ring, sub_add_cancel] at h
  have hG1 : G k = (Int.fib (k - 1) : ℝ) * G 0 + (Int.fib k : ℝ) * G 1 := by
    have h := add_eq hG 0 k
    rwa [zero_add, zero_add] at h
  have hG2 := (fib_mul_gibonacci_add_eq_gibonacci G hG k 0).symm
  simp only [zero_add, add_zero] at hG2
  have hF : (Int.fib (k + 1) : ℝ) = Int.fib k + Int.fib (k - 1) := by
    have h := Int.fib_add_two (k - 1)
    rw [show k - 1 + 2 = k + 1 by ring, sub_add_cancel] at h
    rw [h]
    push_cast
    ring
  rw [hGkr, hH1, hH2]
  linear_combination G k * hHsr + H s * Int.fib r * hG2 + Int.fib r * H (s - 1) * hG1 -
    Int.fib r * G 1 * Int.fib k * hH3 + Int.fib r * G 1 * H s * hF

/-- **A sum of two gibonacci products in terms of the seeds.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$. Then for all
integers $k$ and $s$,
$$
H_{k+1} G_{s+1} + H_k G_s = G_0 H_{k+s} + G_1 H_{k+s+1}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 21
(`jis-2024-24.6.2-prop-21`). -/
theorem gibonacci_mul_gibonacci_add_eq_seed_combination
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k s : ℤ) :
    H (k + 1) * G (s + 1) + H k * G s = G 0 * H (k + s) + G 1 * H (k + s + 1) := by
  simpa [show s + (k + 1) = k + s + 1 by ring] using
    gibonacci_mul_add_neg_one_pow_eq_fib_mul G H hG hH 1 (k + 1) s

open gibonacci_mul_add_neg_one_pow_eq_fib_mul in
/-- **Four-index product identity for two gibonacci sequences.** Let
$G, H : \mathbb{Z} \to \mathbb{R}$, written $j \mapsto G_j$ and $j \mapsto H_j$, satisfy
$G_{j+2} = G_{j+1} + G_j$ and $H_{j+2} = H_{j+1} + H_j$ for every integer $j$, and let $F_m$ be
the Fibonacci numbers, extended to negative indices by $F_{-m} = (-1)^{m+1} F_m$. Then for all
integers $k$, $r$, $s$ and $t$,
$$
F_s (G_0 H_{k+r+t-1} + G_1 H_{k+r+t}) - (-1)^r F_{s-r} G_k (H_{t+1} + H_{t-1}) +
(-1)^r G_k H_{s-r+t} = G_{k+s} H_{r+t}.
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 36
(`jis-2024-24.6.2-prop-36`). -/
theorem gibonacci_product_four_index_identity
    (G H : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j)
    (hH : ∀ j : ℤ, H (j + 2) = H (j + 1) + H j) (k r s t : ℤ) :
    (Int.fib s : ℝ) * (G 0 * H (k + r + t - 1) + G 1 * H (k + r + t)) -
        (-1 : ℝ) ^ r * (Int.fib (s - r) : ℝ) * G k * (H (t + 1) + H (t - 1)) +
        (-1 : ℝ) ^ r * G k * H (s - r + t) =
      G (k + s) * H (r + t) := by
  have h := gibonacci_mul_add_neg_one_pow_eq_fib_mul G H hG hH s (r + t) k
  rw [← add_assoc k r t] at h
  have hshift : H (s - r + t) - (Int.fib (s - r) : ℝ) * (H (t + 1) + H (t - 1)) =
      -((-1 : ℝ) ^ (s - r - 1) * H (r + t - s)) := by
    have hforward := fib_mul_gibonacci_add_eq_gibonacci H hH (s - r - 1) t
    rw [show s - r - 1 + 1 = s - r by omega,
      show s - r - 1 + t + 1 = s - r + t by omega] at hforward
    have hback := neg_one_zpow_mul_sub hH t (s - r)
    rw [show t - (s - r) = r + t - s by omega] at hback
    linear_combination hback - hforward
  have hsign : (-1 : ℝ) ^ r * (-1 : ℝ) ^ (s - r - 1) = (-1 : ℝ) ^ (s - 1) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), show r + (s - r - 1) = s - 1 by omega]
  rw [← hsign] at h
  linear_combination -h + (-1 : ℝ) ^ r * G k * hshift

-- The fifth forward difference of the quartic product is 25 times the first difference
-- two steps further on. Only the first two values of each recurrence enter the calculation.
private theorem fwdDiff_five_gibonacci_cube_mul (A B : ℤ → ℝ)
    (hA : ∀ j : ℤ, A (j + 2) = A (j + 1) + A j)
    (hB : ∀ j : ℤ, B (j + 2) = B (j + 1) + B j) :
    (fwdDiff (1 : ℤ))^[5] (fun j => A j ^ 3 * B j) =
      (25 : ℝ) • fun j => fwdDiff (1 : ℤ) (fun k => A k ^ 3 * B k) (j + 2) := by
  funext j
  have steps (C : ℤ → ℝ) (hC : ∀ j : ℤ, C (j + 2) = C (j + 1) + C j) :
      C (j + 2) = C (j + 1) + C j ∧
      C (j + 3) = C (j + 2) + C (j + 1) ∧
      C (j + 4) = C (j + 3) + C (j + 2) ∧
      C (j + 5) = C (j + 4) + C (j + 3) := by
    exact ⟨hC j, by simpa [add_assoc] using hC (j + 1),
      by simpa [add_assoc] using hC (j + 2), by simpa [add_assoc] using hC (j + 3)⟩
  obtain ⟨ha₂, ha₃, ha₄, ha₅⟩ := steps A hA
  obtain ⟨hb₂, hb₃, hb₄, hb₅⟩ := steps B hB
  norm_num [Function.iterate_succ_apply', fwdDiff, add_assoc, Pi.smul_apply, smul_eq_mul]
  rw [ha₅, hb₅, ha₄, hb₄, ha₃, hb₃, ha₂, hb₂]
  ring

-- Iterate the fifth-difference reduction, commuting differences with the shift by two.
private theorem fwdDiff_four_mul_add_one {U : ℤ → ℝ}
    (hU : (fwdDiff (1 : ℤ))^[5] U = (25 : ℝ) • fun j => fwdDiff (1 : ℤ) U (j + 2))
    (n : ℕ) :
    (fwdDiff (1 : ℤ))^[4 * n + 1] U =
      (25 : ℝ) ^ n • fun j => fwdDiff (1 : ℤ) U (j + 2 * (n : ℤ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4 * (n + 1) + 1 = 4 * n + 5 by omega,
      Function.iterate_add_apply, hU, fwdDiff_iter_const_smul]
    funext j
    rw [Pi.smul_apply, fwdDiff_iter_comp_add, ← Function.iterate_succ_apply, ih, Pi.smul_apply]
    simp only [Pi.smul_apply, smul_eq_mul, pow_succ, Nat.cast_succ]
    rw [show j + 2 + 2 * (n : ℤ) = j + 2 * ((n : ℤ) + 1) by ring]
    ring

/-- **Hoggatt–Bicknell-type binomial sum with Fibonacci cubes.** Let $F_m$ denote the Fibonacci
numbers, extended to all integers $m$ by $F_{-m} = (-1)^{m+1} F_m$. If
$G : \mathbb{Z} \to \mathbb{R}$ satisfies $G_{j+2} = G_{j+1} + G_j$ for every integer $j$, then
for every natural number $n$ and all integers $k$ and $r$,
$$
\sum_{j=0}^{4n+1} (-1)^{j+1} \binom{4n+1}{j} F_{j+k}^3 G_{j+r}
= 25^n \left(F_{2n+k+1}^3 G_{2n+r+1} - F_{2n+k}^3 G_{2n+r}\right).
$$

Source: Kunle Adegoke, *Fibonacci Identities via Fibonacci Functions*, Journal of
Integer Sequences 27 (2024), Article 24.6.2, Proposition 31
(`jis-2024-24.6.2-prop-31`). -/
theorem alternating_binomial_sum_fib_cube_mul_gibonacci
    (G : ℤ → ℝ) (hG : ∀ j : ℤ, G (j + 2) = G (j + 1) + G j) (n : ℕ) (k r : ℤ) :
    ∑ j ∈ Finset.range (4 * n + 2), -(-1 : ℝ) ^ j * ((4 * n + 1).choose j : ℝ) *
        (Int.fib (j + k) : ℝ) ^ 3 * G (j + r) =
      (25 : ℝ) ^ n * ((Int.fib (2 * n + k + 1) : ℝ) ^ 3 * G (2 * n + r + 1) -
        (Int.fib (2 * n + k) : ℝ) ^ 3 * G (2 * n + r)) := by
  let A (j : ℤ) : ℝ := Int.fib (j + k)
  let B (j : ℤ) : ℝ := G (j + r)
  let U (j : ℤ) := A j ^ 3 * B j
  have hA (j : ℤ) : A (j + 2) = A (j + 1) + A j := by
    simpa only [A, Int.cast_add, add_right_comm j] using
      congrArg (fun z : ℤ => (z : ℝ)) ((Int.fib_add_two (j + k)).trans (add_comm _ _))
  have hB (j : ℤ) : B (j + 2) = B (j + 1) + B j := by
    simpa only [B, add_right_comm j 2 r, add_right_comm j 1 r] using hG (j + r)
  have hdiff := congrFun (fwdDiff_four_mul_add_one
    (fwdDiff_five_gibonacci_cube_mul A B hA hB) n) 0
  calc
    _ = (fwdDiff (1 : ℤ))^[4 * n + 1] U 0 := by
      rw [fwdDiff_iter_eq_sum_shift]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hs : (-1 : ℝ) ^ (4 * n + 1 - j) = -(-1 : ℝ) ^ j := by
        have hsq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]
          norm_num
        have hodd : (-1 : ℝ) ^ (4 * n + 1) = -1 := by
          rw [pow_succ, pow_mul]
          norm_num
        calc
          _ = (-1 : ℝ) ^ (4 * n + 1 - j) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) := by
            rw [hsq, mul_one]
          _ = _ := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hj', hodd, neg_one_mul]
      simp only [← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_natCast, smul_eq_mul, hs, zero_add, nsmul_eq_mul, mul_one,
        U, A, B, mul_assoc]
    _ = _ := by
      simpa only [Pi.smul_apply, smul_eq_mul, fwdDiff, zero_add,
        U, A, B, add_right_comm (2 * (n : ℤ)) 1] using hdiff

end MetaMathlibExt
