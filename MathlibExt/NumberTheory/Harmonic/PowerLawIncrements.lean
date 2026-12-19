/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import MathlibExt.NumberTheory.Harmonic.GeneralizedHarmonic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Series.StolzCesaro

/-!
# Sequences with exact power-law increments

An increment law fixes the sequence up to translation. Its finite part is a generalized
harmonic number. The real p-series test determines whether there is a finite limit; below
the threshold, the mean value theorem and Stolz–Cesàro give the leading coefficient, not
just the order of growth. At the threshold the harmonic-minus-logarithm limit applies.
All asymptotics are at infinity; no ratio at index zero or one is required. The intermediate-point
argument follows the Stolz–Cesàro comparison in `MathlibExt.NumberTheory.PowerLogSumAsymptotics`,
using a real exponent instead of an integer power times logarithmic factors.
-/

namespace MetaMathlibExt

open Asymptotics Filter
open scoped Topology

/-- `P` has exact power-law increments with coefficient `κ` and exponent `α` if the step
from index `n` to `n + 1` equals `κ / (n + 1) ^ α` at **every** natural index. This puts
no condition on the initial value. -/
@[expose] public def HasPowerLawIncrements (P : ℕ → ℝ) (κ α : ℝ) : Prop :=
  ∀ n : ℕ, P (n + 1) - P n = κ / ((n + 1 : ℕ) : ℝ) ^ α

namespace HasPowerLawIncrements

variable {P : ℕ → ℝ} {κ α : ℝ}

/-- After `n` increments the value is the initial value plus `κ` times the finite
sum `H_n^(α) = ∑_{k=1}^n k^(-α)`, including the empty sum at zero. -/
public theorem eq_generalizedHarmonic (h : HasPowerLawIncrements P κ α) (n : ℕ) :
    P n = P 0 + κ * generalizedHarmonic α n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc P (n + 1) = P n + κ / ((n + 1 : ℕ) : ℝ) ^ α := by linarith only [h n]
         _ = _ := by rw [ih, generalizedHarmonic_succ, div_eq_mul_inv]; ring

/-- A nonnegative coefficient makes the sequence nondecreasing, even for a negative start. -/
public theorem monotone (h : HasPowerLawIncrements P κ α) (hκ : 0 ≤ κ) : Monotone P := by
  apply monotone_nat_of_le_succ
  intro n
  apply sub_nonneg.mp
  rw [h n]
  exact div_nonneg hκ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem summable_steps_iff (α : ℝ) :
    Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ α)⁻¹)) ↔ 1 < α :=
  (summable_nat_add_iff (f := fun n : ℕ => ((n : ℝ) ^ α)⁻¹) 1).trans
    Real.summable_nat_rpow_inv

/-- Above exponent one the finite limit is the initial value plus the scaled p-series. -/
public theorem tendsto_of_one_lt (h : HasPowerLawIncrements P κ α) (hα : 1 < α) :
    Tendsto P atTop (𝓝 (P 0 + κ * ∑' k : ℕ, ((((k + 1 : ℕ) : ℝ) ^ α)⁻¹))) := by
  have hs := ((summable_steps_iff α).2 hα).hasSum.tendsto_sum_nat
  refine ((tendsto_const_nhds (x := P 0)).add (hs.const_mul κ)).congr fun n => ?_
  rw [h.eq_generalizedHarmonic n, generalizedHarmonic_eq_sum_range]

/-- For a positive coefficient the sequence is bounded above exactly when `1 < α`.
It is always bounded below by its initial value, by monotonicity. -/
public theorem bddAbove_range_iff (h : HasPowerLawIncrements P κ α) (hκ : 0 < κ) :
    BddAbove (Set.range P) ↔ 1 < α := by
  constructor
  · rintro ⟨M, hM⟩
    apply (summable_steps_iff α).1
    have hb (n : ℕ) : (∑ k ∈ Finset.range n, ((((k + 1 : ℕ) : ℝ) ^ α)⁻¹)) ≤
        (M - P 0) / κ := by
      rw [← generalizedHarmonic_eq_sum_range, le_div_iff₀ hκ]
      have hn := hM (Set.mem_range_self n)
      rw [h.eq_generalizedHarmonic n] at hn
      linarith only [hn]
    exact summable_of_sum_range_le (fun k => by positivity) hb
  · intro hα
    refine ⟨_, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (h.monotone hκ.le).ge_of_tendsto (h.tendsto_of_one_lt hα) n

/-- For a positive coefficient, convergence to a finite real limit is equivalent to `1 < α`. -/
public theorem exists_tendsto_iff (h : HasPowerLawIncrements P κ α) (hκ : 0 < κ) :
    (∃ L : ℝ, Tendsto P atTop (𝓝 L)) ↔ 1 < α := by
  constructor
  · rintro ⟨L, hL⟩
    apply (h.bddAbove_range_iff hκ).1
    refine ⟨L, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (h.monotone hκ.le).ge_of_tendsto hL n
  · exact fun hα => ⟨_, h.tendsto_of_one_lt hα⟩

/-- At or below exponent one a positive coefficient forces divergence to positive infinity. -/
public theorem tendsto_atTop_of_le_one (h : HasPowerLawIncrements P κ α) (hκ : 0 < κ)
    (hα : α ≤ 1) : Tendsto P atTop atTop := by
  apply tendsto_atTop.2
  intro M
  have hex : ∃ N, M < P N := by
    by_contra! hM
    apply (not_lt_of_ge hα) ((h.bddAbove_range_iff hκ).1 ?_)
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM n
  obtain ⟨N, hN⟩ := hex
  exact (eventually_ge_atTop N).mono fun n hn => hN.le.trans (h.monotone hκ.le hn)

/-- For every real `α < 1`, including negative exponents, `P n` is asymptotic to
`κ / (1 - α) * n ^ (1 - α)` at infinity. -/
public theorem isEquivalent_rpow (h : HasPowerLawIncrements P κ α) (hκ : 0 < κ)
    (hα : α < 1) : P ~[atTop] fun n : ℕ => κ / (1 - α) * (n : ℝ) ^ (1 - α) := by
  let b (x : ℝ) := κ / (1 - α) * x ^ (1 - α)
  let e (n : ℕ) := ((n + 1 : ℕ) : ℝ)
  have hp := sub_pos.mpr hα
  have he (n : ℕ) : e n = (n : ℝ) + 1 := by simp [e]
  have hepos (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hcont : Continuous b :=
    continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr hp.le)
  have hderiv (x : ℝ) (hx : 0 < x) : HasDerivAt b (κ * (x ^ α)⁻¹) x := by
    have hd : HasDerivAt (fun y : ℝ => y ^ (1 - α)) ((1 - α) * x ^ (1 - α - 1)) x :=
      Real.hasDerivAt_rpow_const (Or.inl hx.ne')
    have hc : κ * (x ^ α)⁻¹ = κ / (1 - α) * ((1 - α) * x ^ (1 - α - 1)) := by
      rw [show 1 - α - 1 = -α by ring, Real.rpow_neg hx.le]
      field_simp [hp.ne', (Real.rpow_pos_of_pos hx α).ne'] <;> ring
    rw [hc]
    exact hd.const_mul _
  -- The increment of the comparison function is its derivative at an intermediate point.
  have hm (n : ℕ) : ∃ t ∈ Set.Ioo (n : ℝ) (e n), b (e n) - b n = κ * (t ^ α)⁻¹ := by
    obtain ⟨t, ht, hd⟩ := exists_hasDerivAt_eq_slope b (fun x => κ * (x ^ α)⁻¹)
      (a := (n : ℝ)) (b := e n) (by rw [he]; linarith) hcont.continuousOn
      (fun x hx => hderiv x ((Nat.cast_nonneg n).trans_lt hx.1))
    refine ⟨t, ht, ?_⟩
    simpa only [he, add_sub_cancel_left, div_one] using hd.symm
  choose t ht hd using hm
  have htpos (n : ℕ) : 0 < t n := (Nat.cast_nonneg n).trans_lt (ht n).1
  have hmono : StrictMono (fun n : ℕ => b n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    apply sub_pos.mp
    change 0 < b (e n) - b n
    rw [hd n]
    exact mul_pos hκ (inv_pos.mpr (Real.rpow_pos_of_pos (htpos n) _))
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htop : Tendsto (fun n : ℕ => b n) atTop atTop :=
    ((tendsto_rpow_atTop hp).comp hcast).const_mul_atTop (div_pos hκ hp)
  have heTop : Tendsto e atTop atTop := hcast.comp (tendsto_add_atTop_nat 1)
  -- The intermediate point divided by the right endpoint lies between 1 - 1/(n+1) and 1.
  have hr : Tendsto (fun n => t n / e n) atTop (𝓝 1) := by
    have hl : Tendsto (fun n => 1 - (e n)⁻¹) atTop (𝓝 1) := by
      simpa only [sub_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp heTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
    · exact Eventually.of_forall fun n => calc
        1 - (e n)⁻¹ = (e n - 1) / e n := by rw [sub_div, div_self (hepos n).ne', one_div]
        _ ≤ t n / e n := by
          apply div_le_div_of_nonneg_right _ (hepos n).le
          rw [he]
          linarith [(ht n).1]
    · exact Eventually.of_forall fun n => (div_le_one (hepos n)).2 (ht n).2.le
  have hc : HasDerivAt (fun x : ℝ => x ^ α) (α * (1 : ℝ) ^ (α - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hrpow : Tendsto (fun n => (t n / e n) ^ α) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, Real.one_rpow] using hc.continuousAt.tendsto.comp hr
  apply isEquivalent_of_tendsto_one
  apply stolz_cesaro hmono htop
  refine hrpow.congr fun n => ?_
  change (t n / e n) ^ α = (P (n + 1) - P n) / (b (e n) - b n)
  rw [h n, hd n, Real.div_rpow (htpos n).le (hepos n).le]
  change (t n) ^ α / (e n) ^ α = (κ / (e n) ^ α) / (κ * ((t n) ^ α)⁻¹)
  field_simp [hκ.ne', (Real.rpow_pos_of_pos (htpos n) α).ne',
    (Real.rpow_pos_of_pos (hepos n) α).ne'] <;> ring

private theorem generalizedHarmonic_one_eq_cast (n : ℕ) :
    generalizedHarmonic 1 n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [generalizedHarmonic_succ, harmonic_succ, ih]

/-- At exponent one, `P n` is asymptotic to `κ * log n`. The initial translation contributes
only a constant to the difference, whereas the comparison function tends to infinity. -/
public theorem isEquivalent_log (h : HasPowerLawIncrements P κ 1) (hκ : 0 < κ) :
    P ~[atTop] fun n : ℕ => κ * Real.log n := by
  have hrem : Tendsto (fun n : ℕ => P n - κ * Real.log n) atTop
      (𝓝 (P 0 + κ * Real.eulerMascheroniConstant)) := by
    refine ((tendsto_const_nhds (x := P 0)).add
      (Real.tendsto_harmonic_sub_log.const_mul κ)).congr fun n => ?_
    change P 0 + κ * ((harmonic n : ℝ) - Real.log n) = P n - κ * Real.log n
    rw [h.eq_generalizedHarmonic n, generalizedHarmonic_one_eq_cast]
    ring
  have hlog : Tendsto (fun n : ℕ => κ * Real.log n) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hκ
  apply IsLittleO.isEquivalent
  exact isLittleO_of_tendsto' ((hlog.eventually_gt_atTop 0).mono fun _ hn hz =>
    (hn.ne' hz).elim) (hrem.div_atTop hlog)

end HasPowerLawIncrements

end MetaMathlibExt
