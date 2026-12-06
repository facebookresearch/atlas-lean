/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional MLE for 1:1 matching

For `n₁₀ > 0` discordant pairs with the case exposed and `n₀₁ > 0` with the control exposed,
the conditional log-likelihood `pairedConditionalLogLik` of independent 1:1 pairs is maximized
exactly at `β = log (n₁₀ / n₀₁)` (`pairedConditionalLogLik_max`).

## References

* N. E. Breslow and N. E. Day, *Statistical Methods in Cancer Research, Vol. I: The
  Analysis of Case-Control Studies*, IARC Sci. Publ. 32 (1980), ch. 7, pp. 249–253.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted

/-- **Conditional log-likelihood of independent 1:1 pairs.** For `n₁₀` pairs with the case
exposed and the control unexposed and `n₀₁` pairs with the reverse, the binary-exposure conditional
log-likelihood `n₁₀ log (e^β / (1 + e^β)) + n₀₁ log (1 / (1 + e^β))`. Each pair contributes the log
of its conditional probability given one case in the pair, and the sum is the joint conditional
log-likelihood when the pairs are independent of one another. The denominators `1 + e^β` are
always positive, so no division by zero occurs. -/
noncomputable def pairedConditionalLogLik (n₁₀ n₀₁ : ℕ) (β : ℝ) : ℝ :=
  n₁₀ * Real.log (Real.exp β / (1 + Real.exp β)) + n₀₁ * Real.log (1 / (1 + Real.exp β))

-- Equality in `log u ≤ u - 1` holds only at `u = 1`, by the strict tangent bound.
private theorem log_eq_sub_one_imp_eq_one {u : ℝ} (hu : 0 < u)
    (h : Real.log u = u - 1) : u = 1 := by
  by_contra hne
  have hlt := Real.log_lt_sub_one_of_pos hu hne
  rw [h] at hlt
  exact lt_irrefl _ hlt

-- Equality in the tangent bound `w log z ≤ w log (w/s) + (s z - w)` forces `z = w/s`.
private theorem tangent_bound_eq {w s z : ℝ} (hw : 0 < w) (hs : 0 < s) (hz : 0 < z)
    (h : w * Real.log z = w * Real.log (w / s) + (s * z - w)) : z = w / s := by
  have hq : 0 < w / s := div_pos hw hs
  have h2 : Real.log z - Real.log (w / s) = z / (w / s) - 1 := by
    have h3 : w * (Real.log z - Real.log (w / s)) = w * (z / (w / s) - 1) := by
      have halg : w * (z / (w / s) - 1) = s * z - w := by
        field_simp
      rw [mul_sub, halg]
      linarith only [h]
    exact mul_left_cancel₀ hw.ne' h3
  have hlog : Real.log (z / (w / s)) = z / (w / s) - 1 := by
    rw [Real.log_div hz.ne' hq.ne']
    exact h2
  have hu1 : z / (w / s) = 1 := log_eq_sub_one_imp_eq_one (div_pos hz hq) hlog
  exact (div_eq_one_iff_eq hq.ne').mp hu1

-- For positive weights and `p + q = 1`, `a log p + b log q` is maximized at the fitted
-- frequencies, with equality only there. Each term is bounded by the logarithm's tangent
-- bound; the linear corrections cancel since `p + q = 1`.
private theorem two_point_gibbs (a b p q : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1) :
    a * Real.log p + b * Real.log q ≤
        a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) ∧
      (a * Real.log p + b * Real.log q =
          a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) →
        p = a / (a + b)) := by
  have hab : 0 < a + b := add_pos ha hb
  have hterm (w z : ℝ) (hw : 0 < w) (hz : 0 < z) :
      w * Real.log z ≤ w * Real.log (w / (a + b)) + ((a + b) * z - w) := by
    have hq' := div_pos hw hab
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hz hq')) hw.le
    rw [Real.log_div hz.ne' hq'.ne'] at h
    have halg : w * (z / (w / (a + b)) - 1) = (a + b) * z - w := by
      field_simp
    rw [halg] at h
    linarith only [h]
  have hlin : (a + b) * p - a + ((a + b) * q - b) = 0 := by
    linear_combination (a + b) * hpq
  have h1 := hterm a p ha hp
  have h2 := hterm b q hb hq
  constructor
  · calc a * Real.log p + b * Real.log q
        ≤ (a * Real.log (a / (a + b)) + ((a + b) * p - a)) +
            (b * Real.log (b / (a + b)) + ((a + b) * q - b)) :=
          add_le_add h1 h2
      _ = a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) := by
          linear_combination hlin
  · intro heq
    have e1 : a * Real.log p = a * Real.log (a / (a + b)) + ((a + b) * p - a) := by
      linarith only [h1, h2, hlin, heq]
    exact tangent_bound_eq ha hab hp e1

/-- **Conditional MLE for 1:1 matching** (Breslow and Day 1980, p. 250). For `n₁₀ > 0` discordant
pairs with the case exposed and `n₀₁ > 0` with the control exposed, the conditional
log-likelihood is maximized exactly at `β = log (n₁₀ / n₀₁)`, that is `ψ = e^β = n₁₀ / n₀₁`: its
value there is at least its value at every `β`, with equality only at that point.

Source: Breslow and Day (1980), p. 250. -/
public theorem pairedConditionalLogLik_max {n₁₀ n₀₁ : ℕ} (h₁₀ : 0 < n₁₀) (h₀₁ : 0 < n₀₁)
    (β : ℝ) :
    pairedConditionalLogLik n₁₀ n₀₁ β ≤
        pairedConditionalLogLik n₁₀ n₀₁ (Real.log (n₁₀ / n₀₁)) ∧
      (pairedConditionalLogLik n₁₀ n₀₁ β =
          pairedConditionalLogLik n₁₀ n₀₁ (Real.log (n₁₀ / n₀₁)) ↔
        β = Real.log (n₁₀ / n₀₁)) := by
  have ha : (0 : ℝ) < n₁₀ := Nat.cast_pos.mpr h₁₀
  have hb : (0 : ℝ) < n₀₁ := Nat.cast_pos.mpr h₀₁
  have hab : (0 : ℝ) < (n₁₀ : ℝ) + n₀₁ := add_pos ha hb
  have hden : (0 : ℝ) < 1 + Real.exp β := by positivity
  have hp : (0 : ℝ) < Real.exp β / (1 + Real.exp β) := div_pos (Real.exp_pos _) hden
  have hq : (0 : ℝ) < 1 / (1 + Real.exp β) := div_pos one_pos hden
  have hpq : Real.exp β / (1 + Real.exp β) + 1 / (1 + Real.exp β) = 1 := by
    rw [← add_div, add_comm (Real.exp β) 1, div_self hden.ne']
  have hexp : Real.exp (Real.log ((n₁₀ : ℝ) / n₀₁)) = (n₁₀ : ℝ) / n₀₁ :=
    Real.exp_log (div_pos ha hb)
  have h1ab : (0 : ℝ) < 1 + (n₁₀ : ℝ) / n₀₁ := by positivity
  have hpstar : Real.exp (Real.log ((n₁₀ : ℝ) / n₀₁)) /
      (1 + Real.exp (Real.log ((n₁₀ : ℝ) / n₀₁))) = (n₁₀ : ℝ) / ((n₁₀ : ℝ) + n₀₁) := by
    rw [hexp]
    field_simp
    ring
  have hqstar : 1 / (1 + Real.exp (Real.log ((n₁₀ : ℝ) / n₀₁))) =
      (n₀₁ : ℝ) / ((n₁₀ : ℝ) + n₀₁) := by
    rw [hexp]
    field_simp
    ring
  have hval : pairedConditionalLogLik n₁₀ n₀₁ (Real.log (n₁₀ / n₀₁)) =
      (n₁₀ : ℝ) * Real.log ((n₁₀ : ℝ) / ((n₁₀ : ℝ) + n₀₁)) +
        (n₀₁ : ℝ) * Real.log ((n₀₁ : ℝ) / ((n₁₀ : ℝ) + n₀₁)) := by
    simp only [pairedConditionalLogLik, hpstar, hqstar]
  have hG := two_point_gibbs (n₁₀ : ℝ) (n₀₁ : ℝ) _ _ ha hb hp hq hpq
  rw [hval]
  refine ⟨hG.1, ?_, ?_⟩
  · intro heq
    have hpEq := hG.2 heq
    have hcross : Real.exp β * ((n₁₀ : ℝ) + n₀₁) = (n₁₀ : ℝ) * (1 + Real.exp β) :=
      (div_eq_div_iff hden.ne' hab.ne').mp hpEq
    have heb : Real.exp β * (n₀₁ : ℝ) = (n₁₀ : ℝ) := by linear_combination hcross
    have hexpEq : Real.exp β = (n₁₀ : ℝ) / n₀₁ := (eq_div_iff hb.ne').mpr heb
    calc β = Real.log (Real.exp β) := (Real.log_exp β).symm
      _ = Real.log ((n₁₀ : ℝ) / n₀₁) := by rw [hexpEq]
  · intro hβ
    rw [hβ]
    exact hval

end WantedExt.Biology.StatisticalGenetics.ConditionalLogisticMatchedSetsWanted
