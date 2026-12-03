/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExt.MachineLearning.OptimisticOptimization.DOO
public import CSLibExt.MachineLearning.OptimisticOptimization.Loss
import CSLibExt.MachineLearning.OptimisticOptimization.DOOLoss
import MathlibExt.Algebra.Order.Field.GeomSum

/-!
# The loss of DOO for exponentially decreasing diameters

Under the hypotheses of the loss of DOO, with `δ(h) = c γ^h` for `c > 0` and `0 < γ < 1`, every
run of DOO with budget `n` whose b-values use `δ` has loss at most
`(C / (1 - γ^d))^{1/d} n^{-1/d}` when `d > 0` and `n ≥ 1`, and at most `c γ^{n/C - 1}` when
`d = 0`, with real powers.

## Main statements

* `HierarchicalPartition.IsDOORun.loss_le_of_eq_mul_pow`: the loss of DOO for exponentially
  decreasing diameters.

## Implementation notes

The proof applies `HierarchicalPartition.IsDOORun.exists_isLeast_and_loss_le`, the loss of DOO,
and bounds `δ(h(n))` with the inequality `n ≤ C ∑_{l ≤ h(n)} δ(l)^{-d}` that defines `h(n)`, with
the bound `MathlibExt.geom_sum_inv_le_of_lt_one` on geometric sums of inverse powers, which the
loss of SOO for exponentially decreasing diameters uses too. The statement needs only the
assumptions, DOO and the loss, which this module imports publicly; the loss of DOO and that bound
are used only in the proof.

## References

* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.3.1, Corollary 3.3.
* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Corollary 1.
  Its constant for `d > 0` does not hold in general; the bound here uses the constant of the
  monograph's Corollary 3.3.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable {P : HierarchicalPartition X K}

/-- **Loss of DOO for exponentially decreasing diameters.** Let `P` be a hierarchical partition
of `X` with branching factor `K`, `ℓ` a semi-metric on `X`, and `f : X → ℝ` locally smooth around
a maximizer with respect to `ℓ` (`IsLocallySmoothAroundMax ℓ f`). Let `δ` bound the diameters of
the cells (`P.BoundsDiameters ℓ δ`), let the cells be well shaped for `ℓ` and `δ` with a real
constant `ν` (`P.WellShaped ℓ δ ν`), and let `d ≥ 0` and `C > 0` satisfy the `ν`-near-optimality
condition up to `δ 0` for `f` (`NearOptimalityCondition ℓ f ν (δ 0) d C`), as in the loss of
DOO. Assume moreover that `δ h = c * γ ^ h` for every `h : ℕ`, with `c > 0` and `0 < γ < 1`.
Then every run of DOO with budget `n` whose b-values use `δ` (`P.IsDOORun f δ n e r`) returns the
point `x(n) = P.center r.1 r.2`, whose loss `r_n = loss f (x(n))` satisfies
`r_n ≤ (C / (1 - γ ^ d)) ^ (1 / d) * n ^ (-1 / d)` if `d > 0` and `n ≥ 1`, and
`r_n ≤ c * γ ^ (n / C - 1)` if `d = 0`, where `γ ^ d`, `(·) ^ (1 / d)`, `n ^ (-1 / d)` and
`γ ^ (n / C - 1)` are real powers (`Real.rpow`).

The loss decreases polynomially in `n` when `d > 0` and exponentially when `d = 0`. The
conclusion is the conjunction of the two cases, each with its hypotheses.

The statement allows every real `ν`; the sources take `ν > 0`. -/
theorem IsDOORun.loss_le_of_eq_mul_pow {ℓ : SemiMetric X} {f : X → ℝ}
    (hf : IsLocallySmoothAroundMax ℓ f) {δ : ℕ → ℝ} (hδ : P.BoundsDiameters ℓ δ) {ν d C : ℝ}
    (hshape : P.WellShaped ℓ δ ν) (hcond : NearOptimalityCondition ℓ f ν (δ 0) d C)
    (hd : 0 ≤ d) (hC : 0 < C) {c γ : ℝ} (hc : 0 < c) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hδc : ∀ h, δ h = c * γ ^ h) {n : ℕ} {e : ℕ → Node K} {r : Node K}
    (hrun : P.IsDOORun f δ n e r) :
    (0 < d → 1 ≤ n → loss f (P.center r.1 r.2) ≤
        Real.rpow (C / (1 - Real.rpow γ d)) (1 / d) * Real.rpow (n : ℝ) (-1 / d)) ∧
      (d = 0 → loss f (P.center r.1 r.2) ≤ c * Real.rpow γ ((n : ℝ) / C - 1)) := by
  obtain ⟨h, hleast, hloss⟩ := hrun.exists_isLeast_and_loss_le hf hδ hshape hcond hd hC
  have hmem : (n : ℝ) ≤ C * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d) := hleast.1
  simp only [Real.rpow_eq_pow] at hmem ⊢
  -- `r_n ≤ δ(h(n)) = c γ^{h(n)}`, with `γ^{h(n)}` a real power.
  rw [hδc h, ← Real.rpow_natCast] at hloss
  refine ⟨fun hd₀ hn ↦ ?_, fun hd₀ ↦ ?_⟩
  · -- `d > 0`: let `g = γ^d`, so that `0 < g < 1` and `(c γ^l)^d = c^d g^l`.
    set g := γ ^ d with hg
    have hg₀ : 0 < g := Real.rpow_pos_of_pos hγ₀ d
    have hg₁ : g < 1 := Real.rpow_lt_one hγ₀.le hγ₁ hd₀
    have hpow : ∀ x : ℝ, (γ ^ x) ^ d = g ^ x := fun x ↦ by
      rw [← Real.rpow_mul hγ₀.le, mul_comm, Real.rpow_mul hγ₀.le]
    -- `∑_{l ≤ h} δ(l)^{-d} = c^{-d} ∑_{l ≤ h} 1 / g^l`; and, for `0 < g < 1`,
    -- `∑_{l ≤ k} 1 / g^l ≤ 1 / (g^k (1 - g))` (`MathlibExt.geom_sum_inv_le_of_lt_one`).
    have hsum : ∑ l ∈ range (h + 1), δ l ^ (-d) = c ^ (-d) * ∑ l ∈ range (h + 1), (g ^ l)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hδc l, Real.mul_rpow hc.le (pow_nonneg hγ₀.le l), Real.rpow_neg (pow_nonneg hγ₀.le l),
        ← Real.rpow_pow_comm hγ₀.le]
    -- With `A = c γ^{h(n)}`: `n ≤ C / ((1 - g) A^d)`, so `A^d ≤ C / (1 - g) · n⁻¹`.
    set A := c * γ ^ (h : ℝ) with hA
    have hA₀ : 0 < A := mul_pos hc (Real.rpow_pos_of_pos hγ₀ _)
    have hAd : A ^ d = c ^ d * g ^ h := by
      rw [hA, Real.mul_rpow hc.le (Real.rpow_pos_of_pos hγ₀ _).le, hpow, Real.rpow_natCast]
    have hcd : 0 < c ^ d := Real.rpow_pos_of_pos hc d
    have hgh : 0 < g ^ h := pow_pos hg₀ h
    have h1g : 0 < 1 - g := by linarith
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
    have hnA : (n : ℝ) ≤ C / ((1 - g) * A ^ d) := by
      calc (n : ℝ) ≤ C * (c ^ (-d) * ∑ l ∈ range (h + 1), (g ^ l)⁻¹) := hsum ▸ hmem
        _ ≤ C * (c ^ (-d) * (g ^ h * (1 - g))⁻¹) := by
          gcongr
          simpa only [inv_pow] using MathlibExt.geom_sum_inv_le_of_lt_one hg₀ hg₁ h
        _ = C / ((1 - g) * A ^ d) := by
          rw [Real.rpow_neg hc.le, hAd]
          field_simp
    have hkey : A ^ d ≤ C / (1 - g) * (n : ℝ)⁻¹ := by
      have hAd₀ : 0 < A ^ d := Real.rpow_pos_of_pos hA₀ d
      rw [le_div_iff₀ (by positivity)] at hnA
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← div_eq_mul_inv,
        le_div_iff₀ hn₀]
      nlinarith
    -- Raising to the power `1/d`.
    have hA1 : (A ^ d) ^ (1 / d) = A := by
      rw [← Real.rpow_mul hA₀.le, mul_one_div_cancel hd₀.ne', Real.rpow_one]
    have hn1 : ((n : ℝ)⁻¹) ^ (1 / d) = (n : ℝ) ^ (-1 / d) := by
      rw [← Real.rpow_one (n : ℝ), ← Real.rpow_neg hn₀.le, ← Real.rpow_mul hn₀.le,
        Real.rpow_one]
      ring_nf
    calc loss f (P.center r.1 r.2) ≤ A := hloss
      _ = (A ^ d) ^ (1 / d) := hA1.symm
      _ ≤ (C / (1 - g) * (n : ℝ)⁻¹) ^ (1 / d) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hA₀ d).le hkey (by positivity)
      _ = (C / (1 - g)) ^ (1 / d) * (n : ℝ) ^ (-1 / d) := by
        rw [Real.mul_rpow (by positivity) (by positivity), hn1]
  · -- `d = 0`: every term is `1`, so `n ≤ C (h(n) + 1)` and `h(n) ≥ n / C - 1`.
    subst hd₀
    have hone : ∀ k : ℕ, ∑ l ∈ range k, δ l ^ (-(0 : ℝ)) = k := by
      intro k
      induction k with
      | zero => rw [Finset.sum_range_zero, Nat.cast_zero]
      | succ k ih =>
        rw [Finset.sum_range_succ, ih, neg_zero, Real.rpow_zero]
        push_cast
        ring
    rw [hone, Nat.cast_add, Nat.cast_one] at hmem
    have hle : (n : ℝ) / C - 1 ≤ h := by
      rw [sub_le_iff_le_add, div_le_iff₀ hC]
      linarith
    calc loss f (P.center r.1 r.2) ≤ c * γ ^ (h : ℝ) := hloss
      _ ≤ c * γ ^ ((n : ℝ) / C - 1) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hγ₀ hγ₁.le hle) hc.le

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
