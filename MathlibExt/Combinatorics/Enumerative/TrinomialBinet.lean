/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import MathlibExt.NumberTheory.TrinomialCoefficient
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# The Binet formula for weighted trinomial diagonals

Put `P = w² X + wz X² + z² X³`. The weighted diagonal at `n` is the coefficient
of degree `n` in the finite geometric sum `1 + P + ⋯ + P^n`. Peeling off the
constant term gives a three-term recursion. For each original root `r`, the
quantity `A = w² - wr + r²` satisfies `(r - w) A = z` and the characteristic
polynomial of that recursion. Lagrange interpolation at the original roots
supplies the initial values; the three values of `A` need not be distinct.

## References

* Yassine Otmani, [*The 2-Pascal Triangle and a Related Riordan Array*](https://cs.uwaterloo.ca/journals/JIS/VOL28/Otmani/otmani10.pdf),
  Journal of Integer Sequences 28 (2025), Article 25.3.5, Theorem 28, Eq. (31), p. 19.
  The proof here uses coefficient extraction and a recurrence, not the paper's explicit
  Cardano root formulas.
-/

open Polynomial Finset

namespace MetaMathlibExt

private noncomputable def step (z w : ℂ) : Polynomial ℂ :=
  C (w ^ 2) * X ^ 1 + C (w * z) * X ^ 2 + C (z ^ 2) * X ^ 3

local notation "Q" => (1 + X + X ^ 2 : Polynomial ℂ)

private theorem natDegree_quadratic : (Q).natDegree = 2 := by
  compute_degree!

private theorem scale_quadratic (w : ℂ) : (Q).scaleRoots w = C (w ^ 2) + C w * X + X ^ 2 := by
  ext k
  simp only [coeff_scaleRoots, natDegree_quadratic, coeff_add, coeff_C_mul, coeff_C, coeff_one,
    coeff_X, coeff_X_pow]
  rcases k with _ | _ | _ | k <;> simp

private theorem step_eq (z w : ℂ) : step z w = ((Q).scaleRoots w).comp (C z * X) * X := by
  rw [scale_quadratic]
  simp only [step, pow_one, add_comp, C_comp, mul_comp, X_comp, pow_comp, mul_pow, ← C_pow, C_mul]
  ring

private theorem coeff_step_pow (z w : ℂ) (m n : ℕ) (hm : m ≤ n) :
    (step z w ^ m).coeff n =
      (trinomialCoefficient m (n - m) : ℂ) * w ^ (m * 2 - (n - m)) * z ^ (n - m) := by
  have hmap : (1 + X + X ^ 2 : Polynomial ℕ).map (Nat.castRingHom ℂ) = Q := by simp
  rw [step_eq, mul_pow, coeff_mul_X_pow', ite_eq_left hm, ← pow_comp, comp_C_mul_X_coeff,
    ← pow_scaleRoots_of_isReduced, coeff_scaleRoots, Polynomial.natDegree_pow,
    natDegree_quadratic, ← hmap, ← Polynomial.map_pow, coeff_map]
  rfl

private theorem trinomial_eq_zero_of_lt (m k : ℕ) (hk : 2 * m < k) :
    trinomialCoefficient m k = 0 := by
  unfold trinomialCoefficient
  apply coeff_eq_zero_of_natDegree_lt
  exact (natDegree_pow_le_of_le m (by compute_degree!)).trans_lt (by simpa [mul_comm] using hk)

private noncomputable def geometric (z w : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ j ∈ range (m + 1), step z w ^ j

private noncomputable def diagonal (z w : ℂ) (n : ℕ) : ℂ := (geometric z w n).coeff n

private theorem diagonal_eq_sum (z w : ℂ) (n : ℕ) :
    diagonal z w n = ∑ k ∈ range (2 * n / 3 + 1),
      (trinomialCoefficient (n - k) k : ℂ) * w ^ (2 * n - 3 * k) * z ^ k := by
  let f := fun k : ℕ ↦ (trinomialCoefficient (n - k) k : ℂ) * w ^ (2 * n - 3 * k) * z ^ k
  calc
    diagonal z w n = ∑ j ∈ range (n + 1), (step z w ^ (n - j)).coeff n := by
      rw [diagonal, geometric, finsetSum_coeff]
      simpa only [Nat.add_sub_cancel] using
        (sum_range_reflect (fun j ↦ (step z w ^ j).coeff n) (n + 1)).symm
    _ = ∑ k ∈ range (n + 1), f k := by
      apply sum_congr rfl
      intro k hk
      have hk' : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
      rw [coeff_step_pow z w _ _ (Nat.sub_le ..), show n - (n - k) = k by omega,
        show (n - k) * 2 - k = 2 * n - 3 * k by omega]
    _ = ∑ k ∈ range (2 * n / 3 + 1), f k := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k hk hnot
      have hk' : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
      have hk'' : 2 * n / 3 < k := by simpa only [mem_range, Nat.lt_succ_iff, not_le] using hnot
      simp [f, trinomial_eq_zero_of_lt _ _ (by omega : 2 * (n - k) < k)]

private theorem coeff_geometric_eq_diagonal (z w : ℂ) {m n : ℕ} (h : n ≤ m) :
    (geometric z w m).coeff n = diagonal z w n := by
  simp only [geometric, diagonal, finsetSum_coeff]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ h))
  intro j _ hj
  have hnj : ¬ j ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  rw [step_eq, mul_pow, coeff_mul_X_pow', ite_eq_right hnj]

private theorem geometric_succ (z w : ℂ) (m : ℕ) :
    geometric z w (m + 1) = 1 + step z w * geometric z w m := by
  unfold geometric
  rw [sum_range_succ' (fun j ↦ step z w ^ j) (m + 1), pow_zero, mul_sum, add_comm 1]
  simp only [pow_succ']

private theorem coeff_geometric_succ (z w : ℂ) (m n : ℕ) (hn : 0 < n) :
    (geometric z w (m + 1)).coeff n = w ^ 2 * (geometric z w m).coeff (n - 1) +
      (if 2 ≤ n then w * z * (geometric z w m).coeff (n - 2) else 0) +
      (if 3 ≤ n then z ^ 2 * (geometric z w m).coeff (n - 3) else 0) := by
  rw [geometric_succ, step]
  simp only [add_mul, coeff_add, coeff_one, ite_eq_right hn.ne', zero_add, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', ite_eq_left (Nat.succ_le_of_lt hn), mul_ite, mul_zero]

private theorem diagonal_rec (z w : ℂ) (n : ℕ) :
    diagonal z w (n + 3) = w ^ 2 * diagonal z w (n + 2) +
      w * z * diagonal z w (n + 1) + z ^ 2 * diagonal z w n := by
  rw [diagonal, coeff_geometric_succ _ _ _ _ (by omega)]
  simp only [show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega, ite_true,
    show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
    show n + 3 - 3 = n by omega]
  rw [coeff_geometric_eq_diagonal z w (by omega : n + 2 ≤ n + 2),
    coeff_geometric_eq_diagonal z w (by omega : n + 1 ≤ n + 2),
    coeff_geometric_eq_diagonal z w (by omega : n ≤ n + 2)]

private theorem diagonal_zero (z w : ℂ) : diagonal z w 0 = 1 := by
  simp [diagonal, geometric]

private theorem diagonal_one (z w : ℂ) : diagonal z w 1 = w ^ 2 := by
  rw [diagonal, coeff_geometric_succ z w 0 1 (by omega)]
  rw [coeff_geometric_eq_diagonal z w (Nat.le_refl 0), diagonal_zero]
  norm_num

private theorem diagonal_two (z w : ℂ) : diagonal z w 2 = w ^ 4 + w * z := by
  rw [diagonal, coeff_geometric_succ z w 1 2 (by omega)]
  norm_num
  rw [coeff_geometric_eq_diagonal z w (Nat.le_refl 1),
    coeff_geometric_eq_diagonal z w (Nat.zero_le 1), diagonal_zero, diagonal_one]
  ring

private noncomputable def rootWeight (w r : ℂ) : ℂ := w ^ 2 - w * r + r ^ 2

private theorem root_relation {z w a b c : ℂ} (h₁ : a + b + c = 2 * w)
    (h₂ : a * b + a * c + b * c = 2 * w ^ 2) (h₃ : a * b * c = z + w ^ 3) :
    (a - w) * rootWeight w a = z := by
  unfold rootWeight
  linear_combination a ^ 2 * h₁ - a * h₂ + h₃

private theorem rootWeight_sq {z w r : ℂ} (hr : (r - w) * rootWeight w r = z) :
    rootWeight w r ^ 2 = w ^ 2 * rootWeight w r + z * r := by
  unfold rootWeight at hr ⊢
  linear_combination r * hr

private theorem rootWeight_cube {z w r : ℂ} (hr : (r - w) * rootWeight w r = z) :
    rootWeight w r ^ 3 = w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2 := by
  linear_combination rootWeight w r * rootWeight_sq hr + z * hr

private noncomputable def rootSum (a b c : ℂ) (f : ℂ → ℂ) : ℂ :=
  f a / ((a - b) * (a - c)) + f b / ((b - a) * (b - c)) + f c / ((c - a) * (c - b))

private theorem rootSum_common {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : ℂ → ℂ) : rootSum a b c f =
      ((b - c) * f a - (a - c) * f b + (a - b) * f c) / ((a - b) * (a - c) * (b - c)) := by
  have hba : b - a = -(a - b) := by ring
  have hca : c - a = -(a - c) := by ring
  have hcb : c - b = -(b - c) := by ring
  rw [rootSum, hba, hca, hcb]
  field_simp [sub_ne_zero.mpr hab, sub_ne_zero.mpr hac, sub_ne_zero.mpr hbc]
  ring

private theorem rootSum_add (a b c : ℂ) (f g : ℂ → ℂ) :
    rootSum a b c (fun r ↦ f r + g r) = rootSum a b c f + rootSum a b c g := by
  simp only [rootSum, add_div]
  ring

private theorem rootSum_mul (a b c u : ℂ) (f : ℂ → ℂ) :
    rootSum a b c (fun r ↦ u * f r) = u * rootSum a b c f := by
  simp only [rootSum, div_eq_mul_inv]
  ring

private theorem rootSum_weight {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (w : ℂ) :
    rootSum a b c (rootWeight w) = 1 := by
  rw [rootSum_common hab hac hbc, div_eq_iff (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)) (sub_ne_zero.mpr hbc))]
  unfold rootWeight
  ring

private theorem rootSum_id {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rootSum a b c (fun r ↦ r) = 0 := by
  rw [rootSum_common hab hac hbc]
  ring_nf

private theorem rootSum_one {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rootSum a b c (fun _ ↦ 1) = 0 := by
  rw [rootSum_common hab hac hbc]
  ring_nf

private theorem diagonal_eq_rootSum (z w a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (a - w) * rootWeight w a = z) (hb : (b - w) * rootWeight w b = z)
    (hc : (c - w) * rootWeight w c = z) (n : ℕ) :
    diagonal z w n = rootSum a b c (fun r ↦ rootWeight w r ^ (n + 1)) := by
  let B := fun j : ℕ ↦ rootSum a b c (fun r ↦ rootWeight w r ^ (j + 1))
  have h₀ : B 0 = 1 := by simpa [B] using rootSum_weight hab hac hbc w
  have h₁ : B 1 = w ^ 2 := by
    simp only [B, rootSum, rootWeight_sq ha, rootWeight_sq hb, rootWeight_sq hc] at ⊢
    change rootSum a b c (fun r ↦ w ^ 2 * rootWeight w r + z * r) = _
    rw [rootSum_add, rootSum_mul, rootSum_mul, rootSum_weight hab hac hbc, rootSum_id hab hac hbc]
    ring
  have h₂ : B 2 = w ^ 4 + w * z := by
    simp only [B, rootSum, rootWeight_cube ha, rootWeight_cube hb, rootWeight_cube hc]
    change rootSum a b c (fun r ↦ w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2) = _
    have hfun : (fun r : ℂ ↦ w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2) =
        (fun r ↦ w ^ 2 * rootWeight w r ^ 2 + w * z * rootWeight w r + z ^ 2 * 1) := by
      simp only [mul_one]
    rw [hfun]
    rw [rootSum_add, rootSum_add, rootSum_mul, rootSum_mul, rootSum_mul,
      rootSum_weight hab hac hbc, rootSum_one hab hac hbc]
    change w ^ 2 * B 1 + w * z * 1 + z ^ 2 * 0 = _
    rw [h₁]
    ring
  have hrec (j : ℕ) : B (j + 3) = w ^ 2 * B (j + 2) + w * z * B (j + 1) + z ^ 2 * B j := by
    have hpow {r : ℂ} (hr : (r - w) * rootWeight w r = z) :
        rootWeight w r ^ (j + 3 + 1) = w ^ 2 * rootWeight w r ^ (j + 2 + 1) +
          w * z * rootWeight w r ^ (j + 1 + 1) + z ^ 2 * rootWeight w r ^ (j + 1) := by
      rw [show j + 3 + 1 = j + 1 + 3 by omega, show j + 2 + 1 = j + 1 + 2 by omega,
        pow_add, pow_add, pow_add, rootWeight_cube hr, pow_one]
      ring
    simp only [B, rootSum, hpow ha, hpow hb, hpow hc]
    change rootSum a b c (fun r ↦ w ^ 2 * rootWeight w r ^ (j + 2 + 1) +
      w * z * rootWeight w r ^ (j + 1 + 1) + z ^ 2 * rootWeight w r ^ (j + 1)) = _
    rw [rootSum_add, rootSum_add, rootSum_mul, rootSum_mul, rootSum_mul]
    rfl
  change diagonal z w n = B n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · rw [diagonal_zero, h₀]
    · rw [diagonal_one, h₁]
    · rw [diagonal_two, h₂]
    · rw [diagonal_rec, hrec, ih (n + 2) (by omega), ih (n + 1) (by omega), ih n (by omega)]

/-- **Binet-type formula for diagonal sums of trinomial coefficients.** Write $\binom{n}{k}_2$
for the trinomial coefficient, the coefficient of $t^k$ in $(1+t+t^2)^n$. Let $z, w \in \mathbb{C}$
and let $r_1, r_2, r_3 \in \mathbb{C}$ be pairwise distinct with $r_1 + r_2 + r_3 = 2w$,
$r_1 r_2 + r_1 r_3 + r_2 r_3 = 2w^2$ and $r_1 r_2 r_3 = z + w^3$, that is, let $r_1, r_2, r_3$
be the three distinct zeros of $t^3 - 2wt^2 + 2w^2 t - (z + w^3)$. Then for every
$n \in \mathbb{N}$
$$\sum_{k=0}^{\lfloor 2n/3 \rfloor} \binom{n-k}{k}_2 w^{2n-3k} z^k =
\sum_{i=1}^{3} \frac{(w^2 - w r_i + r_i^2)^{n+1}}{\prod_{j \ne i} (r_i - r_j)}.$$

The paper names the zeros $\alpha_{z,w}, \beta_{z,w}, \bar\beta_{z,w}$ by Cardano's formulas; the
right side is symmetric, so they are given here by Vieta's relations.

Source: Yassine Otmani, *The 2-Pascal Triangle and a Related Riordan Array*, Journal of
Integer Sequences 28 (2025), Article 25.3.5, Theorem 28 (`jis-2025-25.3.5-thm-28`). -/
public theorem sum_trinomialCoefficient_diagonal_binet (z w r₁ r₂ r₃ : ℂ)
    (h₁ : r₁ + r₂ + r₃ = 2 * w) (h₂ : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = 2 * w ^ 2)
    (h₃ : r₁ * r₂ * r₃ = z + w ^ 3) (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n / 3 + 1),
        (trinomialCoefficient (n - k) k : ℂ) * w ^ (2 * n - 3 * k) * z ^ k =
      (w ^ 2 - w * r₁ + r₁ ^ 2) ^ (n + 1) / ((r₁ - r₂) * (r₁ - r₃)) +
        (w ^ 2 - w * r₂ + r₂ ^ 2) ^ (n + 1) / ((r₂ - r₁) * (r₂ - r₃)) +
        (w ^ 2 - w * r₃ + r₃ ^ 2) ^ (n + 1) / ((r₃ - r₁) * (r₃ - r₂)) := by
  rw [← diagonal_eq_sum]
  exact diagonal_eq_rootSum z w r₁ r₂ r₃ h₁₂ h₁₃ h₂₃
    (root_relation h₁ h₂ h₃)
    (root_relation (a := r₂) (b := r₁) (c := r₃)
      (by linear_combination h₁) (by linear_combination h₂) (by linear_combination h₃))
    (root_relation (a := r₃) (b := r₁) (c := r₂)
      (by linear_combination h₁) (by linear_combination h₂) (by linear_combination h₃)) n

end MetaMathlibExt
