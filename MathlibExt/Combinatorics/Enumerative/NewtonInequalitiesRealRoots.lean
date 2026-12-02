/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Basic.Real.Basic
import MathlibExt.Algebra.Polynomial.SplitsDerivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Algebra.Order.Chebyshev

/-!
# Newton's inequalities for polynomials with real zeros

Let `q` be a real polynomial of degree `m` with only real zeros and let `x` be a point where `q`
does not vanish. The logarithmic derivative is `q' / q = ∑ 1 / (x - z)` over the zeros `z`, so
`q'' q = q'² - q² ∑ 1 / (x - z)²`. The Cauchy–Schwarz inequality for the `m` terms `1 / (x - z)`
gives Laguerre's inequality `(m - 1) q'² ≥ m q q''`. At `x = 0` this is Newton's inequality for the
first three coefficients. Newton's inequality at an index `j` follows by applying it to the
`(j - 1)`-th derivative, which has only real zeros by Rolle's theorem.
-/

@[expose] public section

namespace MetaMathlibExt

open Polynomial Filter Topology

/-- The derivative of `y ↦ ∑ (y - z)⁻¹` over a multiset of points `z` away from `x`. -/
private lemma hasDerivAt_sum_inv (s : Multiset ℝ) (x : ℝ) (hx : ∀ z ∈ s, x ≠ z) :
    HasDerivAt (fun y => (s.map fun z => (y - z)⁻¹).sum)
      (-(s.map fun z => ((x - z) ^ 2)⁻¹).sum) x := by
  induction s using Multiset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | cons a s ih =>
    have h1 : HasDerivAt (fun y => (y - a)⁻¹) (-((x - a) ^ 2)⁻¹) x := by
      have := HasDerivAt.inv (HasDerivAt.sub_const a (hasDerivAt_id x))
        (sub_ne_zero.mpr (hx a (by simp)))
      exact this.congr_deriv (by simp [neg_div])
    have h2 := ih (fun z hz => hx z (Multiset.mem_cons_of_mem hz))
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (HasDerivAt.add h1 h2).congr_deriv (by ring)

/-- **Laguerre's inequality at the origin.** If a real polynomial `q` of degree `m` has only real
zeros and `q 0 ≠ 0`, then `m q(0) q''(0) ≤ (m - 1) q'(0) ^ 2`. -/
private lemma laguerre_zero {q : ℝ[X]} (hq : q.Splits) (hq0 : q.eval 0 ≠ 0) :
    (q.natDegree : ℝ) * (q.eval 0 * (derivative (derivative q)).eval 0) ≤
      ((q.natDegree : ℝ) - 1) * (derivative q).eval 0 ^ 2 := by
  set s := q.roots with hs
  have hcard : (s.card : ℝ) = q.natDegree := by
    exact_mod_cast (splits_iff_card_roots.mp hq)
  have hroot : ∀ z ∈ s, (0 : ℝ) ≠ z := by
    intro z hz h
    rw [← h] at hz
    exact hq0 ((mem_roots'.mp hz).2)
  set S : ℝ → ℝ := fun y => (s.map fun z => (y - z)⁻¹).sum with hS
  have hlog : ∀ᶠ y in 𝓝 (0 : ℝ), (derivative q).eval y = q.eval y * S y := by
    filter_upwards [q.continuous.continuousAt.eventually_ne hq0] with y hy
    simpa only [one_div] using hq.eval_derivative_eq_eval_mul_sum hy
  have hS0 := hasDerivAt_sum_inv s 0 hroot
  have hprod : HasDerivAt (fun y => q.eval y * S y)
      ((derivative q).eval 0 * S 0 + q.eval 0 * -(s.map fun z => ((0 - z) ^ 2)⁻¹).sum) 0 :=
    HasDerivAt.mul (q.hasDerivAt 0) hS0
  have hd2 : HasDerivAt (fun y => (derivative q).eval y)
      ((derivative (derivative q)).eval 0) 0 := (derivative q).hasDerivAt 0
  have hd2' : HasDerivAt (fun y => (derivative q).eval y)
      ((derivative q).eval 0 * S 0 + q.eval 0 * -(s.map fun z => ((0 - z) ^ 2)⁻¹).sum) 0 :=
    HasDerivAt.congr_of_eventuallyEq hprod hlog
  have hsecond := hd2.unique hd2'
  have hfirst : (derivative q).eval 0 = q.eval 0 * S 0 := hlog.self_of_nhds
  set T := (s.map fun z => ((0 - z) ^ 2)⁻¹).sum with hT
  have hCS : S 0 ^ 2 ≤ (q.natDegree : ℝ) * T := by
    have := Multiset.sq_sum_le_card_mul_sum_sq (s.map fun z => (0 - z)⁻¹)
    simpa [Multiset.map_map, Function.comp_def, hcard, hS, hT, inv_pow] using this
  rw [hsecond, hfirst]
  have hq2 : 0 ≤ q.eval 0 ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hq2 (sub_nonneg.mpr hCS)]

/-- The iterated derivative of a real polynomial with only real zeros has only real zeros. -/
private lemma splits_iterate_derivative {p : ℝ[X]} (hp : p.Splits) (k : ℕ) :
    (derivative^[k] p).Splits := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative ih

/-- **Newton's inequalities.** Let $p(x) = \sum_{j=0}^{n} a_j x^j$ be a real polynomial of degree
$n \ge 2$ that splits over $\mathbb{R}$, that is, all $n$ of its zeros, counted with
multiplicity, are real. Then for every $j$ with $1 \le j \le n - 1$,
$$a_j^2 \ge \frac{j + 1}{j} \cdot \frac{n - j + 1}{n - j} \, a_{j-1} a_{j+1}.$$

Source: Moussa Benoumhani, *The Distribution of the Number of Fixed Points in k-Permutations*,
INTEGERS 24 (2024), Article A54, Theorem 1 (`integers-2024-A54-thm-1`). -/
public theorem newton_inequality_of_real_roots {p : ℝ[X]} {n : ℕ} (hn : 2 ≤ n)
    (hdeg : p.natDegree = n) (hsplit : p.Splits) {j : ℕ} (hj : 1 ≤ j)
    (hjn : j ≤ n - 1) :
    ((j + 1 : ℝ) / j) * (((n : ℝ) - j + 1) / ((n : ℝ) - j)) *
        (p.coeff (j - 1) * p.coeff (j + 1)) ≤ p.coeff j ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  set q := derivative^[k] p with hq
  have hqs : q.Splits := splits_iterate_derivative hsplit k
  have hc : ∀ i, q.coeff i = ((i + k).descFactorial k : ℝ) * p.coeff (i + k) := by
    intro i
    rw [hq, coeff_iterate_derivative, nsmul_eq_mul]
  -- The degree of `q` is `n - k`.
  have hqdeg : q.natDegree = n - k := by
    refine le_antisymm (hdeg ▸ natDegree_iterate_derivative p k) ?_
    refine le_natDegree_of_ne_zero ?_
    rw [hc, show n - k + k = n by omega]
    refine mul_ne_zero ?_ ?_
    · exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
    · rw [← hdeg]
      exact leadingCoeff_ne_zero.mpr (by
        rintro rfl
        simp at hdeg
        omega)
  have hc0 : q.eval 0 = (k.factorial : ℝ) * p.coeff k := by
    rw [← coeff_zero_eq_eval_zero, hc]
    simp [Nat.descFactorial_self]
  have hc1 : (derivative q).eval 0 = ((k + 1).factorial : ℝ) * p.coeff (k + 1) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, hc]
    have h := Nat.factorial_mul_descFactorial (show k ≤ 1 + k by omega)
    rw [show 1 + k - k = 1 by omega, Nat.factorial_one, one_mul] at h
    rw [h, show 1 + k = k + 1 by ring]
    simp
  have hc2 : (derivative (derivative q)).eval 0 =
      ((k + 2).factorial : ℝ) * p.coeff (k + 2) := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, coeff_derivative, hc]
    have h := Nat.factorial_mul_descFactorial (show k ≤ 2 + k by omega)
    rw [show 2 + k - k = 2 by omega, Nat.factorial_two] at h
    have hR : (((k + 2).descFactorial k : ℕ) : ℝ) * 2 = (((k + 2).factorial : ℕ) : ℝ) := by
      rw [show 2 + k = k + 2 by ring] at h
      exact_mod_cast (by omega : (k + 2).descFactorial k * 2 = (k + 2).factorial)
    simp only [show 2 + k = k + 2 by ring, zero_add]
    push_cast
    linear_combination (p.coeff (k + 2)) * hR
  have hm : (2 : ℝ) ≤ (q.natDegree : ℝ) := by
    rw [hqdeg]
    exact_mod_cast (by omega : 2 ≤ n - k)
  have hmn : (q.natDegree : ℝ) = (n : ℝ) - k := by
    rw [hqdeg, Nat.cast_sub (by omega)]
  by_cases h0 : p.coeff k = 0
  · rw [Nat.add_sub_cancel, h0, zero_mul, mul_zero]
    positivity
  have hq0 : q.eval 0 ≠ 0 := by
    rw [hc0]
    exact mul_ne_zero (by positivity) h0
  have hL := laguerre_zero hqs hq0
  rw [hc0, hc1, hc2, hmn] at hL
  have hF : (0 : ℝ) < k.factorial := by positivity
  have hf1 : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf2 : ((k + 2).factorial : ℝ) = (k + 2) * (k + 1) * k.factorial := by
    rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hf1, hf2] at hL
  have hnk : (k : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
  have hden : (0 : ℝ) < (n : ℝ) - (k + 1) := by linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  push_cast
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_iff₀ (mul_pos hk1 hden)]
  have hpos : (0 : ℝ) < (k.factorial : ℝ) ^ 2 * ((k : ℝ) + 1) := by positivity
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith [hL]

end MetaMathlibExt
