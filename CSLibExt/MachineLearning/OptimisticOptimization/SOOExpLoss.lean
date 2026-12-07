/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.Assumptions
public import CSLibExt.MachineLearning.OptimisticOptimization.Loss
public import CSLibExt.MachineLearning.OptimisticOptimization.SOO
import CSLibExt.MachineLearning.OptimisticOptimization.SOOLoss
import MathlibExt.Algebra.Order.Field.GeomSum

/-!
# The loss of SOO for exponentially decreasing diameters

Under the hypotheses of the loss of SOO, with `d > 0` and `δ(h) = c γ^h` for `c > 0` and
`0 < γ < 1`, every run of SOO with budget `n ≥ 1` and the constant depth function `H ≥ 1` has loss
at most `max ((C / (1 - γ^d))^{1/d} γ^{-1} (n / H)^{-1/d}) (c γ^H)`, with real powers.

## Main statements

* `HierarchicalPartition.IsSOORun.loss_le_max_of_eq_mul_pow`: the loss of SOO for exponentially
  decreasing diameters.

## Implementation notes

The proof applies `HierarchicalPartition.IsSOORun.exists_isLeast_and_loss_le`, the loss of SOO,
and bounds `δ(h(n))` with the inequality `n ≤ C H ∑_{l ≤ h(n)} δ(l)^{-d}` that defines `h(n)`. The
statement needs only the assumptions, SOO and the loss, which this module imports publicly; the
loss of SOO is used only in the proof.

## References

* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 4.1.1, Corollary 4.3.
-/

@[expose] public section

open Finset

namespace Cslib.MachineLearning.OptimisticOptimization

variable {X : Type*} {K : ℕ}

namespace HierarchicalPartition

variable {P : HierarchicalPartition X K}

/-- **Loss of SOO for exponentially decreasing diameters.** Let `P` be a hierarchical partition
of `X` with branching factor `K`, `ℓ` a semi-metric on `X`, and `f : X → ℝ` locally smooth around
a maximizer with respect to `ℓ` (`IsLocallySmoothAroundMax ℓ f`). Let `δ` bound the diameters of
the cells (`P.BoundsDiameters ℓ δ`), let the cells be well shaped for `ℓ` and `δ` with a real
constant `ν` (`P.WellShaped ℓ δ ν`), and let `d > 0` and `C > 0` satisfy the `ν`-near-optimality
condition up to `δ 0` for `f` (`NearOptimalityCondition ℓ f ν (δ 0) d C`). Assume moreover that
`δ h = c * γ ^ h` for every `h : ℕ`, with `c > 0` and `0 < γ < 1`. Let `H ≥ 1` and `n ≥ 1` be
integers. Then every run of SOO with budget `n` and the constant depth function `h_max(t) = H`
(`P.IsSOORun f (fun _ ↦ H) n e r`) returns the point `x(n) = P.center r.1 r.2`, whose loss
`r_n = loss f (x(n))` satisfies
`r_n ≤ max ((C / (1 - γ ^ d)) ^ (1 / d) * γ⁻¹ * (n / H) ^ (-1 / d)) (c * γ ^ H)`, where `γ ^ d`,
`(·) ^ (1 / d)` and `(n / H) ^ (-1 / d)` are real powers (`Real.rpow`) and `γ ^ H` is the `H`-th
power of `γ`.

For a depth `H` that grows like `(log n) ^ a` with `a > 1`, the second term decreases faster than
every power of `n`, so for large `n` the bound is the first term, of order `n ^ (-1 / d)` up to a
power of `log n`. For `d = 0`, the bound of the loss of SOO applies.

The hypothesis `n ≥ 1` is needed: in the formal statement, `(n / H) ^ (-1 / d)` is a real power
(`Real.rpow`), and the real power of `0` with a nonzero exponent is `0`, so for `n = 0` the bound
would be `c * γ ^ H`, which the loss of the root, the point returned with budget `0`, can exceed.

The statement allows every real `ν`, not only `ν > 0`. In the formal statement, `x(n)` is the center
of the node that the run returns. -/
theorem IsSOORun.loss_le_max_of_eq_mul_pow {ℓ : SemiMetric X} {f : X → ℝ}
    (hf : IsLocallySmoothAroundMax ℓ f) {δ : ℕ → ℝ} (hδ : P.BoundsDiameters ℓ δ) {ν d C : ℝ}
    (hshape : P.WellShaped ℓ δ ν) (hcond : NearOptimalityCondition ℓ f ν (δ 0) d C)
    (hd : 0 < d) (hC : 0 < C) {c γ : ℝ} (hc : 0 < c) (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hδc : ∀ h, δ h = c * γ ^ h) {H n : ℕ} (hH : 1 ≤ H) (hn : 1 ≤ n) {e : ℕ → Node K}
    {r : Node K} (hrun : P.IsSOORun f (fun _ ↦ H) n e r) :
    loss f (P.center r.1 r.2) ≤
      max (Real.rpow (C / (1 - Real.rpow γ d)) (1 / d) * γ⁻¹ *
        Real.rpow ((n : ℝ) / H) (-1 / d)) (c * γ ^ H) := by
  obtain ⟨h, hleast, hloss⟩ := hrun.exists_isLeast_and_loss_le hf hδ hshape hcond hd.le hC hH
  have hmem : (n : ℝ) ≤ C * H * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d) := hleast.1
  have hH₀ : (0 : ℝ) < H := by exact_mod_cast hH
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hn
  -- `m = n / H ≤ C ∑_{l ≤ h(n)} δ(l)^{-d}`.
  set m := (n : ℝ) / H with hmdef
  have hm₀ : 0 < m := div_pos hn₀ hH₀
  have hm : m ≤ C * ∑ l ∈ range (h + 1), Real.rpow (δ l) (-d) := by
    rw [hmdef, div_le_iff₀ hH₀]
    linarith
  simp only [Real.rpow_eq_pow] at hm
  -- With `g = γ^d`, so that `0 < g < 1`: `δ(l)^{-d} = c^{-d} / g^l`, and the geometric sum.
  set g := γ ^ d with hg
  have hg₀ : 0 < g := Real.rpow_pos_of_pos hγ₀ d
  have hg₁ : g < 1 := Real.rpow_lt_one hγ₀.le hγ₁ hd
  have hsum : ∑ l ∈ range (h + 1), δ l ^ (-d) = c ^ (-d) * ∑ l ∈ range (h + 1), (g ^ l)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hδc l, Real.mul_rpow hc.le (pow_nonneg hγ₀.le l), Real.rpow_neg (pow_nonneg hγ₀.le l),
      ← Real.rpow_pow_comm hγ₀.le]
  -- With `B = c γ^{h(n)}`: `m ≤ C / ((1 - g) B^d)`, so `B^d ≤ C / (1 - g) · m⁻¹`.
  set B := c * γ ^ h with hB
  have hB₀ : 0 < B := mul_pos hc (pow_pos hγ₀ h)
  have hBd : B ^ d = c ^ d * g ^ h := by
    rw [hB, Real.mul_rpow hc.le (pow_nonneg hγ₀.le h), ← Real.rpow_natCast γ h,
      ← Real.rpow_mul hγ₀.le, mul_comm (h : ℝ) d, Real.rpow_mul hγ₀.le, Real.rpow_natCast]
  have hcd : 0 < c ^ d := Real.rpow_pos_of_pos hc d
  have hgh : 0 < g ^ h := pow_pos hg₀ h
  have h1g : 0 < 1 - g := by linarith
  have hmB : m ≤ C / ((1 - g) * B ^ d) := by
    calc m ≤ C * (c ^ (-d) * ∑ l ∈ range (h + 1), (g ^ l)⁻¹) := hsum ▸ hm
      _ ≤ C * (c ^ (-d) * ((1 - g) * g ^ h)⁻¹) := by
        gcongr
        simpa only [inv_pow, mul_comm (1 - g)] using MathlibExt.geom_sum_inv_le_of_lt_one hg₀ hg₁ h
      _ = C / ((1 - g) * B ^ d) := by
        rw [Real.rpow_neg hc.le, hBd]
        field_simp
  have hBd' : B ^ d ≤ C / (1 - g) * m⁻¹ := by
    have hBd₀ : 0 < B ^ d := Real.rpow_pos_of_pos hB₀ d
    rw [le_div_iff₀ (by positivity)] at hmB
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hm₀]
    nlinarith
  -- Raising to the power `1/d`: `c γ^{h(n)} ≤ (C / (1 - g))^{1/d} m^{-1/d}`.
  have hB1 : (B ^ d) ^ (1 / d) = B := by
    rw [← Real.rpow_mul hB₀.le, mul_one_div_cancel hd.ne', Real.rpow_one]
  have hm1 : (m⁻¹) ^ (1 / d) = m ^ (-1 / d) := by
    rw [← Real.rpow_one m, ← Real.rpow_neg hm₀.le, ← Real.rpow_mul hm₀.le, Real.rpow_one]
    ring_nf
  set A := Real.rpow (C / (1 - Real.rpow γ d)) (1 / d) with hA
  set M := Real.rpow m (-1 / d) with hM
  have hkey : c * γ ^ h ≤ A * M := by
    calc c * γ ^ h = B := rfl
      _ = (B ^ d) ^ (1 / d) := hB1.symm
      _ ≤ (C / (1 - g) * m⁻¹) ^ (1 / d) :=
        Real.rpow_le_rpow (Real.rpow_pos_of_pos hB₀ d).le hBd' (by positivity)
      _ = A * M := by
        rw [Real.mul_rpow (by positivity) (by positivity), hm1]
        rfl
  have hA₀ : 0 ≤ A := by
    have hg₁ : Real.rpow γ d < 1 := Real.rpow_lt_one hγ₀.le hγ₁ hd
    exact (Real.rpow_pos_of_pos (div_pos hC (by linarith)) _).le
  have hM₀ : 0 ≤ M := (Real.rpow_pos_of_pos (div_pos hn₀ hH₀) _).le
  have hγinv : 1 ≤ γ⁻¹ := (one_le_inv₀ hγ₀).2 hγ₁.le
  -- Multiplying by `γ⁻¹ ≥ 1` bounds the first term.
  have hfirst : c * γ ^ h ≤ A * γ⁻¹ * M := by
    calc c * γ ^ h ≤ A * M := hkey
      _ = A * 1 * M := by rw [mul_one]
      _ ≤ A * γ⁻¹ * M := by gcongr
  -- `r_n ≤ δ(min(h(n), H + 1))`, and `δ` is nonincreasing.
  rcases le_total h (H + 1) with hle | hle
  · rw [min_eq_left hle, hδc] at hloss
    exact hloss.trans (hfirst.trans (le_max_left _ _))
  · rw [min_eq_right hle, hδc] at hloss
    have hpow : γ ^ (H + 1) ≤ γ ^ H := pow_le_pow_of_le_one hγ₀.le hγ₁.le (Nat.le_succ H)
    exact hloss.trans ((mul_le_mul_of_nonneg_left hpow hc.le).trans (le_max_right _ _))

end HierarchicalPartition

end Cslib.MachineLearning.OptimisticOptimization
