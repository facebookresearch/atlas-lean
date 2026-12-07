/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.List.ModifyLast
public import MathlibExt.NumberTheory.KamanoLandenPolyBernoulliCSumFormula

/-!
# Weight-two values of the zeroth generalized poly-Bernoulli numbers

When $(c_0,d_0) = (0,1)$ and all the matrices $g_1,\dots,g_s$ are the identity, the zeroth
numbers $C_0$ and $B_0$ at weight two are products of the sums of their weight vectors. Only the
linear term of the generating series before differentiation is needed.

## References

* Ken Kamano, *A Generalization of the Landen Connection Formula and Generalized Poly-Bernoulli
  Numbers*, INTEGERS 24 (2024), Article A77, pp. 1–12, Table 1, Equation (6), and the generating
  functions at the start of Section 4. https://doi.org/10.5281/zenodo.13768787
-/

open PowerSeries

namespace MetaMathlibExt

/-- **Zeroth generalized poly-Bernoulli numbers for identity forms at weight two.** If
$(c_0,d_0)=(0,1)$ and every $g_i$ for $1 \le i \le s$ is the identity, then for any real weight
vectors $\beta,\gamma$ with sums $b$ and $c$, respectively, the zeroth numbers are
$C_0^{((2),g,(\beta,\gamma))}=b^2$ and
$C_0^{((1,1),g,(\beta,\gamma))}=B_0^{((2),g,(\beta,\gamma))}=bc$. -/
public theorem generalizedPolyBernoulli_weight_two_zero_of_identity (D : LandenData)
    (h₀ : D.c₀ = 0) (h₁ : D.d₀ = 1) (ha : ∀ i, D.a i = 1) (hb : ∀ i, D.b i = 0)
    (hc : ∀ i, D.c i = 0) (hd : ∀ i, D.d i = 1) (β γ : Fin D.s → ℝ) :
    generalizedPolyBernoulliC D β γ [2] 0 = (∑ i, β i) ^ 2 ∧
      generalizedPolyBernoulliC D β γ [1, 1] 0 = (∑ i, β i) * (∑ i, γ i) ∧
      generalizedPolyBernoulliB D β γ [2] 0 = (∑ i, β i) * (∑ i, γ i) := by
  have hz : landenExpVariable D = exp ℝ - 1 := by simp [landenExpVariable, h₀, h₁]
  have hz₀ : constantCoeff (landenExpVariable D) = 0 := by simp [hz]
  have hder (f : ℝ⟦X⟧) : constantCoeff (derivative f) = coeff 1 f := by
    simp [← coeff_zero_eq_constantCoeff_apply, coeff_derivative]
  have hsubst (f : ℝ⟦X⟧) : coeff 1 (subst (landenExpVariable D) f) = coeff 1 f := by
    have hconst : constantCoeff (subst (landenExpVariable D) (derivative f)) =
        constantCoeff (derivative f) := by
      simpa [constantCoeff_eq] using
        constantCoeff_subst_of_constantCoeff_zero hz₀ (derivative f)
    rw [← hder, derivative_subst (HasSubst.of_constantCoeff_zero' hz₀), map_mul,
      hconst, hder, hder, hz]
    simp [PowerSeries.coeff_exp]
  have hstep (w : Fin D.s → ℝ) (f : ℝ⟦X⟧) :
      coeff 1 (integralDivX (D.formSeries w * f)) = (∑ i, w i) * coeff 1 f := by
    have hw : D.formSeries w = C (∑ i, w i) := by
      simp only [LandenData.formSeries, ha, hb, hc, hd, landenFormSeries_identity, mul_one, map_sum]
    simp only [integralDivX, coeff_mk, hw, coeff_C_mul, Nat.cast_one, div_one]
  have hbase : coeff 1 (generalizedMultiplePolylog D β γ [1]) = 1 := by
    rw [generalizedMultiplePolylog_one]
    norm_num [integralDivX, landenFormSeries, linearFractionalPoleSeries, h₀, h₁]
  have htwo : coeff 1 (generalizedMultiplePolylog D β γ [2]) = ∑ i, β i := by
    rw [show ([2] : List ℕ) = [] ++ [0 + 2] from rfl, generalizedMultiplePolylog_up,
      hstep, List.nil_append, Nat.zero_add, hbase, mul_one]
  have htwoOnes : coeff 1 (generalizedMultiplePolylog D β γ [1, 1]) = ∑ i, γ i := by
    rw [show ([1, 1] : List ℕ) = [1] ++ [1] from rfl,
      generalizedMultiplePolylog_right D β γ [1] (by simp), hstep, hbase, mul_one]
  have hfirst (l : List ℕ) : generalizedPolyBernoulliC D β γ l 0 =
      coeff 1 (generalizedMultiplePolylog D β γ (l.modifyLast (· + 1))) := by
    rw [generalizedPolyBernoulliC_eq_coeff, hsubst]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hfirst, show ([2] : List ℕ).modifyLast (· + 1) = [] ++ [1 + 2] from
        List.modifyLast_concat (· + 1) 2 [],
      generalizedMultiplePolylog_up, hstep, List.nil_append, htwo, pow_two]
  · rw [hfirst, show ([1, 1] : List ℕ).modifyLast (· + 1) = [1] ++ [0 + 2] from
        List.modifyLast_concat (· + 1) 1 [1],
      generalizedMultiplePolylog_up, hstep, Nat.zero_add,
      show ([1] : List ℕ) ++ [1] = [1, 1] from rfl, htwoOnes]
  · simp only [generalizedPolyBernoulliB, Nat.factorial_zero, Nat.cast_one, one_mul,
      coeff_zero_eq_constantCoeff_apply, hder, hsubst]
    rw [generalizedMultiplePolylog_right D β γ [2] (by simp), hstep, htwo, mul_comm]

end MetaMathlibExt
