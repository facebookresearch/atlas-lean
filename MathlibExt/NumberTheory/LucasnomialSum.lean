/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import MathlibExt.NumberTheory.LucasPolytopicNumber
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sum formula for Lucasnomial coefficients

A first-order recurrence for Lucas brackets gives a weighted Pascal recurrence for
Lucasnomial coefficients. Iterating it along a column gives the sum formula for nondegenerate
Lucas parameters with real roots of the characteristic polynomial and for positive column-sum
length. For those parameters and roots, the Lucas triangular numbers satisfy a recurrence and a
weighted sum at every natural index, and a mixed-root identity at positive indices. Both root
formulas allow coincident roots.

## References

* Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
  Journal of Integer Sequences 28 (2025), Article 25.5.6, pp. 1–19, Theorem 2 (p. 6)
  and Theorem 3 (pp. 7–8).
-/

namespace MetaMathlibExt

/-- **First-order recurrence from the two Lucas roots.** For nondegenerate Lucas parameters
$(s,t)$ and real $x,y$ with $x+y=s$ and $xy=-t$, the bracket at $n+1$ is $x$ times the
bracket at $n$ plus $y^n$, for every natural index $n$. No distinction between the roots
is required. -/
public theorem lucasBracket_succ_of_roots (P : LucasParameters) {x y : ℝ}
    (hs : x + y = P.s) (ht : x * y = -P.t) (n : ℕ) :
    lucasBracket P (n + 1) = x * lucasBracket P n + y ^ n := by
  induction n with
  | zero => simp [(lucasBracket_zero_one P).1, (lucasBracket_zero_one P).2]
  | succ n ih =>
    have hstep : lucasBracket P (n + 2) =
        P.s * lucasBracket P (n + 1) + P.t * lucasBracket P n :=
      (lucasBracketAux_recurrence P.s P.t).2.2 n
    rw [hstep, ← hs, show P.t = -(x * y) by rw [ht, neg_neg], pow_succ]
    linear_combination y * ih

namespace lucasnomial_succ_eq_sum_lucasPolytopic

variable (P : LucasParameters) {x y : ℝ} (hs : x + y = P.s) (ht : x * y = -P.t)

include hs ht

private theorem bracket_add (n m : ℕ) :
    lucasBracket P (n + m) = x ^ m * lucasBracket P n + y ^ n * lucasBracket P m := by
  induction m with
  | zero => simp [lucasBracket, lucasBracketAux]
  | succ m ih =>
    rw [← Nat.add_assoc, lucasBracket_succ_of_roots P hs ht (n + m), ih,
      lucasBracket_succ_of_roots P hs ht m, pow_succ, pow_add]
    ring

private theorem pascal (n d : ℕ) :
    lucasnomial P ((n + 1) + (d + 1)) (d + 1) =
      x ^ (d + 1) * lucasnomial P ((n + 1) + d) (d + 1) +
      y ^ (n + 1) * lucasnomial P ((n + 1) + d) d := by
  simp (disch := omega) only [lucasnomial, ite_eq_left, Nat.add_sub_cancel,
    show n + 1 + d - (d + 1) = n by omega]
  rw [← Nat.add_assoc, lucasFactorial_succ P (n + 1 + d),
    Nat.add_assoc (n + 1) d 1, bracket_add P hs ht (n + 1) (d + 1)]
  rw [lucasFactorial_succ P d, lucasFactorial_succ P n]
  field_simp [lucasFactorial_ne_zero, lucasBracket_ne_zero P (Nat.succ_ne_zero _)]

private theorem sum_formula (n d : ℕ) (hn : 1 ≤ n) :
    lucasnomial P (n + d) (d + 1) =
      ∑ k ∈ Finset.Icc 1 n, x ^ ((d + 1) * (n - k)) * y ^ (k - 1) *
        lucasnomial P (k + d - 1) d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  clear hn
  induction m with
  | zero =>
    simp [Nat.add_comm 1 d, lucasnomial, lucasFactorial_ne_zero]
  | succ m ih =>
    rw [show (m + 1) + 1 + d = (m + 1) + (d + 1) by omega, pascal P hs ht m d,
      ih, Finset.mul_sum, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1 + 1)]
    simp only [Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, Nat.add_sub_cancel,
      show m + 1 + 1 + d - 1 = m + 1 + d by omega]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := (Finset.mem_Icc.mp hk).2
    rw [show m + 1 + 1 - k = 1 + (m + 1 - k) by omega, Nat.mul_add, Nat.mul_one, pow_add]
    ring

end lucasnomial_succ_eq_sum_lucasPolytopic

open lucasnomial_succ_eq_sum_lucasPolytopic in
/-- **Sum formula for Lucasnomial coefficients.** Let $(s, t)$ be nondegenerate Lucas parameters,
with Lucasnomial coefficients $\binom{n}{k}_{s,t}$, and let $\varphi$ and $\varphi'$ be real
numbers with $\varphi + \varphi' = s$ and $\varphi \varphi' = -t$. For all natural numbers
$n \ge 1$ and $d$,
$$\binom{n+d}{d+1}_{s,t} = \sum_{k=1}^{n} \varphi^{(d+1)(n-k)} \varphi'^{k-1}
\binom{k+d-1}{d}_{s,t},$$
and the same holds with $\varphi$ and $\varphi'$ exchanged.

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Theorem 2
(`jis-2025-25.5.6-thm-2`). -/
public theorem lucasnomial_succ_eq_sum_lucasPolytopic (P : LucasParameters) (φ φ' : ℝ)
    (hsum : φ + φ' = P.s) (hprod : φ * φ' = -P.t) (n d : ℕ) (hn : 1 ≤ n) :
    lucasnomial P (n + d) (d + 1) =
        ∑ k ∈ Finset.Icc 1 n, φ ^ ((d + 1) * (n - k)) * φ' ^ (k - 1) *
          lucasnomial P (k + d - 1) d ∧
      lucasnomial P (n + d) (d + 1) =
        ∑ k ∈ Finset.Icc 1 n, φ' ^ ((d + 1) * (n - k)) * φ ^ (k - 1) *
          lucasnomial P (k + d - 1) d := by
  exact ⟨sum_formula P hsum hprod n d hn,
    sum_formula P ((add_comm φ' φ).trans hsum) ((mul_comm φ' φ).trans hprod) n d hn⟩

-- Cancel the common factorial; at zero the coefficient and the product both vanish.
private theorem lucasnomial_succ_two (P : LucasParameters) (n : ℕ) :
    lucasnomial P (n + 1) 2 = lucasBracket P (n + 1) * lucasBracket P n / lucasBracket P 2 := by
  cases n with
  | zero =>
    rw [lucasnomial_eq_zero_of_lt P (by decide : 1 < 2), (lucasBracket_zero_one P).1,
      mul_zero, zero_div]
  | succ n =>
    have hf : lucasFactorial P 2 = lucasBracket P 2 := by
      rw [lucasFactorial_succ P 1, lucasFactorial_succ P 0, lucasFactorial_zero,
        (lucasBracket_zero_one P).2, mul_one, one_mul]
    rw [lucasnomial_of_le P (by omega : 2 ≤ n + 1 + 1), show n + 1 + 1 - 2 = n by omega,
      lucasFactorial_succ P (n + 1), lucasFactorial_succ P n, hf]
    field_simp [lucasFactorial_ne_zero P n, lucasBracket_ne_zero P (by decide : 2 ≠ 0)]

/-- **Identities for the Lucas triangular numbers.** Let $(s, t)$ be nondegenerate Lucas
parameters and let $\varphi, \varphi'$ be real numbers with $\varphi + \varphi' = s$ and
$\varphi\varphi' = -t$; write $\{n\}_{s,t}$ for the Lucas brackets and $\binom{n}{k}_{s,t}$ for
the Lucasnomial coefficients. Then
$\binom{n+1}{2}_{s,t} = t\binom{n}{2}_{s,t} + \{n\}_{s,t}^2$ and
$\binom{n+1}{2}_{s,t} = \sum_{k=1}^{n} t^{n-k}\{k\}_{s,t}^2$ for every natural number $n$, and
$\varphi'^{n-1}\binom{n+1}{2}_{s,t} + \varphi^{n+1}\binom{n}{2}_{s,t} =
\frac{\varphi^n + \varphi'^n}{\{2\}_{s,t}}\{n\}_{s,t}^2$ for every natural number $n \ge 1$.

Source: Ronald Orozco López, *Simplicial d-Polytopic Numbers Defined on Lucas Sequences*,
Journal of Integer Sequences 28 (2025), Article 25.5.6, Theorem 3
(`jis-2025-25.5.6-thm-3`). -/
public theorem lucasTriangular_identities (P : LucasParameters) (φ φ' : ℝ)
    (hsum : φ + φ' = P.s) (hprod : φ * φ' = -P.t) :
    (∀ n : ℕ, lucasnomial P (n + 1) 2 = P.t * lucasnomial P n 2 + lucasBracket P n ^ 2) ∧
    (∀ n : ℕ, 1 ≤ n →
      φ' ^ (n - 1) * lucasnomial P (n + 1) 2 + φ ^ (n + 1) * lucasnomial P n 2 =
        (φ ^ n + φ' ^ n) / lucasBracket P 2 * lucasBracket P n ^ 2) ∧
    (∀ n : ℕ, lucasnomial P (n + 1) 2 =
      ∑ k ∈ Finset.Icc 1 n, P.t ^ (n - k) * lucasBracket P k ^ 2) := by
  have hb := lucasBracketAux_recurrence P.s P.t
  have hzero : lucasBracket P 0 = 0 := hb.1
  have htwo : lucasBracket P 2 = P.s := by
    change lucasBracketAux P.s P.t 2 = P.s
    rw [hb.2.2 0, hb.1, hb.2.1, mul_one, mul_zero, add_zero]
  have recurrence (n : ℕ) :
      lucasnomial P (n + 1) 2 = P.t * lucasnomial P n 2 + lucasBracket P n ^ 2 := by
    cases n with
    | zero => simp [hzero]
    | succ n =>
      have hstep : lucasBracket P (n + 2) =
          P.s * lucasBracket P (n + 1) + P.t * lucasBracket P n := hb.2.2 n
      rw [lucasnomial_succ_two P (n + 1), lucasnomial_succ_two P n, hstep, htwo]
      field_simp [P.s_ne_zero]
      ring
  refine ⟨recurrence, ?_, ?_⟩
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have h₁ := lucasBracket_succ_of_roots P hsum hprod m
    have h₂ := lucasBracket_succ_of_roots P ((add_comm φ' φ).trans hsum)
      ((mul_comm φ' φ).trans hprod) (m + 1)
    have hmix : φ' ^ m * lucasBracket P (m + 2) + φ ^ (m + 2) * lucasBracket P m =
        (φ ^ (m + 1) + φ' ^ (m + 1)) * lucasBracket P (m + 1) := by
      rw [h₂, pow_succ φ (m + 1), pow_succ φ' m]
      linear_combination -(φ ^ (m + 1)) * h₁
    rw [lucasnomial_succ_two P (m + 1), lucasnomial_succ_two P m, Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one]
    field_simp [lucasBracket_ne_zero P (by decide : 2 ≠ 0)]
    linear_combination lucasBracket P (m + 1) * hmix
  · intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [recurrence (n + 1), ih, Finset.mul_sum,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
      simp only [Nat.sub_self, pow_zero, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [show n + 1 - k = n - k + 1 by have := (Finset.mem_Icc.mp hk).2; omega, pow_succ]
      ring

end MetaMathlibExt
