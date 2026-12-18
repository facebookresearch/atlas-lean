/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Growth of sequences seen through their nth roots

Taking nth roots separates polynomial growth from growth faster than every fixed
exponential. The factorial estimate uses the convergence of the exponential series terms.
-/

public section

open Filter Topology Set

namespace Real

/-- **Divergence of nth roots and domination of all positive exponentials.**
Let $(u_n)$ be a real sequence with $u_n>0$ for all sufficiently large $n$. Then
$u_n^{1/n}\to+\infty$ if and only if $C^n/u_n\to0$ for every real $C>0$. Only
positive indices on that tail matter for these limits.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.16, p. 72, https://www.jirka.org/ra/. The hint concerns $C^n/n!$; the
equivalence for an arbitrary eventually positive sequence is derived here. -/
theorem tendsto_nth_root_atTop_iff_pow_div_tendsto_zero {u : ℕ → ℝ}
    (hu : ∀ᶠ n in atTop, 0 < u n) :
    Tendsto (fun n : ℕ ↦ (u n) ^ (n : ℝ)⁻¹) atTop atTop ↔
      ∀ C : ℝ, 0 < C → Tendsto (fun n : ℕ ↦ C ^ n / u n) atTop (𝓝 0) := by
  constructor
  · intro h C hc
    refine squeeze_zero' (hu.mono fun n hn ↦ div_nonneg (pow_nonneg hc.le n) hn.le) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    filter_upwards [hu, eventually_gt_atTop (0 : ℕ), h.eventually_ge_atTop (2 * C)] with n hun hn hr
    have hp : (2 * C) ^ n ≤ u n := by
      simpa only [Real.rpow_natCast] using
        (Real.le_rpow_inv_iff_of_pos (by positivity : 0 ≤ 2 * C) hun.le
          (by exact_mod_cast hn : 0 < (n : ℝ))).mp hr
    calc C ^ n / u n ≤ C ^ n / (2 * C) ^ n :=
           div_le_div_of_nonneg_left (pow_nonneg hc.le n) (by positivity) hp
         _ = (2 : ℝ)⁻¹ ^ n := by rw [← div_pow]; congr 1; field_simp
  · intro h
    refine tendsto_atTop.mpr fun B ↦ ?_
    let C := max B 1
    have hc : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [hu, eventually_gt_atTop (0 : ℕ), (h C hc).eventually_lt_const zero_lt_one]
      with n hun hn hratio
    have hpow : C ^ n < u n := (div_lt_one hun).mp hratio
    exact (le_max_left B 1).trans ((Real.le_rpow_inv_iff_of_pos hc.le hun.le
      (by exact_mod_cast hn : 0 < (n : ℝ))).mpr (by simpa only [Real.rpow_natCast] using hpow.le))

/-- **The nth roots of factorials tend to positive infinity.**
The real numbers $(n!)^{1/n}$ tend to $+\infty$ as the positive integer $n$ tends to
infinity.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.16, p. 72, https://www.jirka.org/ra/. The exercise asks for unboundedness;
divergence to positive infinity is the stronger conclusion derived here from its hint. -/
theorem tendsto_factorial_nth_root_atTop :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) ^ (n : ℝ)⁻¹) atTop atTop := by
  apply (tendsto_nth_root_atTop_iff_pow_div_tendsto_zero (u := fun n ↦ (n.factorial : ℝ))
    (.of_forall fun n ↦ by positivity)).mpr
  exact fun C _ ↦ FloorSemiring.tendsto_pow_div_factorial_atTop C

/-- **Unboundedness of the positive-index factorial roots.**
There is no real upper bound on the set of values $(k!)^{1/k}$ as $k$ ranges over
all positive integers.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.16, p. 72, https://www.jirka.org/ra/. -/
theorem not_bddAbove_factorial_nth_roots :
    ¬ BddAbove (range (fun n : ℕ ↦ ((n + 1).factorial : ℝ) ^ ((n : ℝ) + 1)⁻¹)) := by
  intro hb
  have hf := tendsto_factorial_nth_root_atTop.comp (tendsto_add_atTop_nat 1)
  apply not_isBoundedUnder_of_tendsto_atTop hf
  simpa only [Function.comp_def, Nat.cast_add_one] using hb.isBoundedUnder_of_range (f := atTop)

/-- **Limit of the nth root of a square plus one.**
For positive integers $n$ tending to infinity the real numbers $(n^2+1)^{1/n}$
converge to $1$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§2.2, Exercise 2.2.15, p. 72, https://www.jirka.org/ra/. -/
theorem tendsto_nth_root_sq_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2 + 1) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  have hupper : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (3 / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (tendsto_rpow_div_mul_add 3 1 0 zero_ne_one).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · exact .of_forall fun n ↦ Real.one_le_rpow (by nlinarith [sq_nonneg (n : ℝ)]) (by positivity)
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hc : (n : ℝ) ^ 2 + 1 ≤ (n : ℝ) ^ 3 := by
      nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hn'), sq_nonneg ((n : ℝ) - 2)]
    calc ((n : ℝ) ^ 2 + 1) ^ (n : ℝ)⁻¹ ≤ ((n : ℝ) ^ 3) ^ (n : ℝ)⁻¹ :=
           Real.rpow_le_rpow (by positivity) hc (by positivity)
         _ = (n : ℝ) ^ (3 / (n : ℝ)) := by
           rw [← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul (by positivity)]
           norm_num [div_eq_mul_inv]

end Real
