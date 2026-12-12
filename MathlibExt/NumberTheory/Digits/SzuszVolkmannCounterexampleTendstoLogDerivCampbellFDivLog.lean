/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexample
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.Digits.SzuszVolkmannCounterexampleCampbellH1SumAndYRelations

/-!
# Growth exponent of the derivative of Campbell's interpolation

On each decade `[10 ^ k, 10 ^ (k + 1))` with `k ≥ 2`, the derivative of Campbell's
interpolation lies between `10 ^ k / 10` and `181 * 10 ^ k / 10`.
Differentiability on the positive half-line identifies it
with the affine slope or the continuous integrand, including the joining points. These
bounds give a constant bound on the difference of logarithms.

## Main results

* `MetaMathlibExt.tendsto_log_deriv_campbellF_div_log`: the logarithmic growth exponent
  of the derivative is one.

Source: John M. Campbell, *A Counterexample to a Purported Construction of Normal Numbers*,
Journal of Integer Sequences 29 (2026), Article 26.3.4, Lemma 7
(`jis-2026-26.3.4-lem-7`).
-/

namespace MetaMathlibExt

@[expose] public section

namespace tendsto_log_deriv_campbellF_div_log

open Set

private theorem h2slope_eq (k : ℕ) (hk : 1 ≤ k) :
    ((campbellH2 (10 ^ (k + 1) - 1) : ℝ) - campbellH2 (10 ^ k)) / (9 * 10 ^ k - 1) =
      (10 ^ k : ℝ) := by
  have h := (campbellH1_sum_and_y_relations.2 (k + 1) (by omega)).1
  rw [Nat.add_sub_cancel] at h
  exact_mod_cast h

private theorem h2jump_bounds (k : ℕ) (hk : 1 ≤ k) :
    (10 : ℝ) ^ k ≤ (campbellH2 (10 ^ (k + 1)) : ℝ) - campbellH2 (10 ^ (k + 1) - 1) ∧
      (campbellH2 (10 ^ (k + 1)) : ℝ) - campbellH2 (10 ^ (k + 1) - 1) ≤ 10 ^ (k + 1) := by
  have hJ := (campbellH1_sum_and_y_relations.2 (k + 1) (by omega)).2
  have hJ' : (campbellH2 (10 ^ (k + 1)) : ℝ) - campbellH2 (10 ^ (k + 1) - 1) =
      (10 : ℝ) ^ (2 * ((k + 1) / 2)) := by
    exact_mod_cast hJ
  have hlo : k ≤ 2 * ((k + 1) / 2) := by omega
  have hhi : 2 * ((k + 1) / 2) ≤ k + 1 := by omega
  rw [hJ']
  constructor
  · exact pow_le_pow_right₀ (by norm_num) hlo
  · exact pow_le_pow_right₀ (by norm_num) hhi

private theorem affine_between (A P s w lo hi : ℝ) (hlo : lo ≤ w) (hhi : w ≤ hi)
    (hs : s = A * (hi - lo) + P) (hA : 0 ≤ A) :
    P ≤ A * (w - lo) + P ∧ A * (w - lo) + P ≤ s := by
  have e1 : 0 ≤ A * (w - lo) := mul_nonneg hA (by linarith)
  have e2 : A * (w - lo) ≤ A * (hi - lo) := by
    apply mul_le_mul_of_nonneg_left _ hA
    linarith
  constructor <;> linarith

private theorem affine_between_neg (A P s w lo hi : ℝ) (hlo : lo ≤ w) (hhi : w ≤ hi)
    (hs : s = A * (hi - lo) + P) (hA : A < 0) :
    s ≤ A * (w - lo) + P ∧ A * (w - lo) + P ≤ P := by
  have e1 : A * (hi - lo) ≤ A * (w - lo) :=
    mul_le_mul_of_nonpos_left (by linarith) (le_of_lt hA)
  have e2 : A * (w - lo) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hA) (by linarith)
  constructor <;> linarith

private theorem h3_bounds (k : ℕ) (hk : 1 ≤ k) (t : ℝ)
    (htL : (10 : ℝ) ^ (k + 1) - 1 ≤ t) (htR : t ≤ (10 : ℝ) ^ (k + 1)) :
    (10 : ℝ) ^ k / 10 ≤ campbellH3 (k + 1) t ∧
      campbellH3 (k + 1) t ≤ 181 * 10 ^ k / 10 := by
  let J : ℝ := (campbellH2 (10 ^ (k + 1)) : ℝ) - campbellH2 (10 ^ (k + 1) - 1)
  have hP : (10 : ℝ) ^ (k + 1) = 10 * 10 ^ k := by ring
  have hXpos : (0 : ℝ) < 10 ^ k := by positivity
  obtain ⟨hHlo, hHhi⟩ := h2jump_bounds k hk
  have hBlo : (10 : ℝ) ^ k / 10 ≤ 2 * J - 19 * 10 ^ k / 10 := by linarith
  have hBhi : 2 * J - 19 * 10 ^ k / 10 ≤ 181 * 10 ^ k / 10 := by
    linarith [hHhi, hP]
  have hcenter : campbellH3 (k + 1) t =
        if t ≤ 10 * 10 ^ k - 1 / 10 then
          (20 * J - 29 * 10 ^ k) / 9 * (t - (10 * 10 ^ k - 1)) + 10 ^ k
        else (119 * 10 ^ k - 20 * J) * (t - 10 * 10 ^ k) + 10 * 10 ^ k := by
    have e1 : (10 : ℝ) ^ (k + 1) = 10 * 10 ^ k := by ring
    have e2 : (10 : ℝ) ^ (2 * (k + 1)) = 100 * (10 ^ k) ^ 2 := by ring
    have e3 : (10 : ℝ) ^ (2 * (k + 1) - 1) = 10 * (10 ^ k) ^ 2 := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      ring
    simp only [campbellH3, J, e1, e2, e3, Nat.add_sub_cancel]
    split_ifs <;> ring
  by_cases ht : t ≤ 10 * 10 ^ k - 1 / 10
  · rw [hcenter, ite_eq_left ht]
    have hs : 2 * J - 19 * 10 ^ k / 10 =
        (20 * J - 29 * 10 ^ k) / 9 * ((10 * 10 ^ k - 1 / 10) - (10 * 10 ^ k - 1)) +
          10 ^ k := by ring
    by_cases hA : 0 ≤ (20 * J - 29 * 10 ^ k) / 9
    · obtain ⟨g1, g2⟩ := affine_between _ _ _ _ _ _ (by linarith [hP, htL]) ht hs hA
      constructor
      · linarith [g1, hXpos]
      · linarith [g2, hBhi]
    · push Not at hA
      obtain ⟨g1, g2⟩ := affine_between_neg _ _ _ _ _ _ (by linarith [hP, htL]) ht hs hA
      constructor
      · linarith [g1, hBlo]
      · linarith [g2, hXpos]
  · push Not at ht
    rw [hcenter, ite_eq_right (not_le.2 ht)]
    have hs : (10 : ℝ) * 10 ^ k =
        (119 * 10 ^ k - 20 * J) * (10 * 10 ^ k - (10 * 10 ^ k - 1 / 10)) +
          (2 * J - 19 * 10 ^ k / 10) := by ring
    have hrecenter : (119 * 10 ^ k - 20 * J) * (t - 10 * 10 ^ k) + 10 * 10 ^ k =
        (119 * 10 ^ k - 20 * J) * (t - (10 * 10 ^ k - 1 / 10)) +
          (2 * J - 19 * 10 ^ k / 10) := by ring
    rw [hrecenter]
    by_cases hC : 0 ≤ (119 * 10 ^ k - 20 * J)
    · obtain ⟨g1, g2⟩ := affine_between _ _ _ _ _ _ (le_of_lt ht) (by linarith [hP, htR]) hs hC
      constructor
      · linarith [g1, hBlo]
      · linarith [g2, hXpos]
    · push Not at hC
      obtain ⟨g1, g2⟩ := affine_between_neg _ _ _ _ _ _ (le_of_lt ht) (by linarith [hP, htR])
        hs hC
      constructor
      · linarith [g1, hXpos]
      · linarith [g2, hBhi]

private theorem deriv_block (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx : x ∈ Icc ((10 : ℝ) ^ k) (10 ^ (k + 1) - 1)) : deriv campbellF x = 10 ^ k := by
  have hp : (10 : ℝ) ≤ 10 ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 10
  have hP : (10 : ℝ) ^ (k + 1) = 10 * 10 ^ k := by ring
  have hlt : (10 : ℝ) ^ k < 10 ^ (k + 1) - 1 := by linarith
  have hd : DifferentiableAt ℝ campbellF x :=
    campbellF_differentiableOn.differentiableAt (Ioi_mem_nhds (by linarith [hx.1]))
  have hblock : EqOn campbellF
      (fun x => (campbellH2 (10 ^ k) : ℝ) + (x - 10 ^ k) * 10 ^ k)
      (Icc ((10 : ℝ) ^ k) (10 ^ (k + 1) - 1)) := by
    have hk10 : 10 ≤ 10 ^ k := Nat.le_self_pow (by omega) 10
    have hp : (10 : ℝ) ≤ 10 ^ k := by exact_mod_cast hk10
    intro x hx
    dsimp only
    rcases hx.1.eq_or_lt with h | h
    · have hf := floor_campbellF_eq_campbellH2.2 (10 ^ k) hk10
      push_cast at hf
      simp [← h, hf]
    · have hlog : Nat.log 10 ⌊x⌋₊ = k :=
        Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_floor (by exact_mod_cast h.le))
          ((Nat.floor_lt (by linarith : 0 ≤ x)).2
            (by exact_mod_cast (show x < (10 : ℝ) ^ (k + 1) by linarith [hx.2])))
      simp only [campbellF, show ¬ x ≤ 100 / 11 by linarith,
        show ¬ x ≤ 10 by linarith, hlog, ite_false, Nat.add_sub_cancel, hx.2, ite_true]
      have hD : (9 : ℝ) * 10 ^ k - 1 ≠ 0 := by
        have hpos : (0 : ℝ) < 9 * 10 ^ k - 1 := by linarith
        exact ne_of_gt hpos
      have hdiff := (div_eq_iff hD).mp (h2slope_eq k (by omega))
      have hy2 : (campbellH2 (10 ^ (k + 1) - 1) : ℝ) =
          (campbellH2 (10 ^ k) : ℝ) + 10 ^ k * (9 * 10 ^ k - 1) := by linarith
      have hP : (10 : ℝ) ^ (k + 1) = 10 * 10 ^ k := by ring
      rw [hy2, hP, div_eq_iff hD]
      ring
  have hb : HasDerivAt (fun y => (campbellH2 (10 ^ k) : ℝ) + (y - 10 ^ k) * 10 ^ k)
      (10 ^ k) x := by
    simpa using ((((hasDerivAt_id' x).sub_const (10 ^ k)).mul_const (10 ^ k)).const_add
      (campbellH2 (10 ^ k) : ℝ))
  exact (uniqueDiffOn_Icc hlt x hx).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
    (hb.hasDerivWithinAt.congr_of_mem hblock hx)

private theorem deriv_tail (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx : x ∈ Ico ((10 : ℝ) ^ (k + 1) - 1) (10 ^ (k + 1))) :
    deriv campbellF x = campbellH3 (k + 1) x := by
  have hp : (10 : ℝ) ≤ 10 ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 10
  have hP : (10 : ℝ) ^ (k + 1) = 10 * 10 ^ k := by ring
  have hd : DifferentiableAt ℝ campbellF x :=
    campbellF_differentiableOn.differentiableAt (Ioi_mem_nhds (by linarith [hx.1]))
  have htail : EqOn campbellF (fun x => (campbellH2 (10 ^ (k + 1) - 1) : ℝ) +
        ∫ t in ((10 : ℝ) ^ (k + 1) - 1)..x, campbellH3 (k + 1) t)
      (Ico ((10 : ℝ) ^ (k + 1) - 1) (10 ^ (k + 1))) := by
    intro x hx
    dsimp only
    rcases hx.1.eq_or_lt with h | h
    · have hcast : ((10 ^ (k + 1) - 1 : ℕ) : ℝ) = (10 : ℝ) ^ (k + 1) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_one]
      rw [← h, intervalIntegral.integral_same, add_zero, ← hcast,
        floor_campbellF_eq_campbellH2.2 _
          (by have h10 := Nat.le_self_pow (by omega : k ≠ 0) 10; rw [pow_succ]; omega)]
    · have hlog : Nat.log 10 ⌊x⌋₊ = k :=
        Nat.log_eq_of_pow_le_of_lt_pow
          (Nat.le_floor (by exact_mod_cast (show (10 : ℝ) ^ k ≤ x by linarith)))
          ((Nat.floor_lt (by linarith : 0 ≤ x)).2 (by exact_mod_cast hx.2))
      simp only [campbellF, show ¬ x ≤ 100 / 11 by linarith,
        show ¬ x ≤ 10 by linarith, hlog, ite_false, Nat.add_sub_cancel, not_le.2 h]
  have hc : Continuous (campbellH3 (k + 1)) := by
    unfold campbellH3
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id' continuous_const ?_
    intro t ht
    rw [ht]
    have e1 : (10 : ℝ) ^ (k + 1) = 10 * 10 ^ k := by ring
    have e2 : (10 : ℝ) ^ (2 * (k + 1)) = 100 * (10 ^ k) ^ 2 := by ring
    have e3 : (10 : ℝ) ^ (2 * (k + 1) - 1) = 10 * (10 ^ k) ^ 2 := by
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      ring
    simp only [Nat.add_sub_cancel, e1, e2, e3]
    ring
  have ht := (hc.integral_hasStrictDerivAt
    ((10 : ℝ) ^ (k + 1) - 1) x).hasDerivAt.const_add
    (campbellH2 (10 ^ (k + 1) - 1) : ℝ)
  exact (uniqueDiffOn_Ico _ _ x hx).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt
    (ht.hasDerivWithinAt.congr_of_mem htail hx)

private theorem deriv_bounds (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx1 : (10 : ℝ) ^ k ≤ x) (hx2 : x < (10 : ℝ) ^ (k + 1)) :
    (10 : ℝ) ^ k / 10 ≤ deriv campbellF x ∧ deriv campbellF x ≤ 181 * 10 ^ k / 10 := by
  have hXpos : (0 : ℝ) < 10 ^ k := by positivity
  by_cases hcut : x ≤ (10 : ℝ) ^ (k + 1) - 1
  · rw [deriv_block k hk x ⟨hx1, hcut⟩]
    constructor <;> linarith
  · push Not at hcut
    rw [deriv_tail k hk x ⟨hcut.le, hx2⟩]
    exact h3_bounds k (by omega) x hcut.le hx2.le

private theorem abs_log_deriv_sub (k : ℕ) (hk : 2 ≤ k) (x : ℝ)
    (hx1 : (10 : ℝ) ^ k ≤ x) (hx2 : x < (10 : ℝ) ^ (k + 1)) :
    |Real.log (deriv campbellF x) - Real.log x| ≤ Real.log 181 := by
  have hXpos : (0 : ℝ) < 10 ^ k := by positivity
  have h10 : (0 : ℝ) < Real.log 10 := Real.log_pos (by norm_num)
  obtain ⟨hlo, hhi⟩ := deriv_bounds k hk x hx1 hx2
  have hdpos : (0 : ℝ) < deriv campbellF x := lt_of_lt_of_le (by linarith) hlo
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (by positivity) hx1
  have hloglo : (k : ℝ) * Real.log 10 - Real.log 10 ≤ Real.log (deriv campbellF x) := by
    have e : Real.log ((10 : ℝ) ^ k / 10) = (k : ℝ) * Real.log 10 - Real.log 10 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_pow]
    rw [← e]
    exact Real.log_le_log (by positivity) hlo
  have hloghi : Real.log (deriv campbellF x)
      ≤ Real.log 181 + (k : ℝ) * Real.log 10 - Real.log 10 := by
    have e : Real.log (181 * 10 ^ k / 10) = Real.log 181 + (k : ℝ) * Real.log 10 - Real.log 10 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]
    rw [← e]
    exact Real.log_le_log hdpos hhi
  have hlogxlo : (k : ℝ) * Real.log 10 ≤ Real.log x := by
    have e : Real.log ((10 : ℝ) ^ k) = (k : ℝ) * Real.log 10 := Real.log_pow _ _
    rw [← e]
    exact Real.log_le_log (by positivity) hx1
  have hlogxhi : Real.log x ≤ (k : ℝ) * Real.log 10 + Real.log 10 := by
    have e : Real.log ((10 : ℝ) ^ (k + 1)) = (k : ℝ) * Real.log 10 + Real.log 10 := by
      rw [Real.log_pow]
      push_cast
      ring
    rw [← e]
    exact Real.log_le_log hxpos hx2.le
  have h181 : 2 * Real.log 10 ≤ Real.log 181 := by
    have hle : Real.log 100 ≤ Real.log 181 := Real.log_le_log (by norm_num) (by norm_num)
    have e100 : Real.log (100 : ℝ) = 2 * Real.log 10 := by
      have h100 : (100 : ℝ) = 10 ^ 2 := by norm_num
      rw [h100, Real.log_pow]
      norm_num
    linarith
  rw [abs_le]
  constructor <;> linarith

end tendsto_log_deriv_campbellF_div_log

/-- **Growth exponent of the derivative of Campbell's interpolation.** For Campbell's
interpolation $f$, $\log f'(x) / \log x \to 1$ as $x \to \infty$ over the reals; that is,
$\eta(f') = 1$, where $\eta(h) = \lim_{x \to \infty} \log h(x) / \log x$. Here $f'(x)$ is taken
to be $0$ at any point where $f$ is not differentiable, and $\log 0 = 0$.

Source: John M. Campbell, *A Counterexample to a Purported Construction of Normal Numbers*,
Journal of Integer Sequences 29 (2026), Article 26.3.4, Lemma 7
(`jis-2026-26.3.4-lem-7`). -/
public theorem tendsto_log_deriv_campbellF_div_log :
    Filter.Tendsto (fun x => Real.log (deriv campbellF x) / Real.log x) Filter.atTop (nhds 1) := by
  have key : ∀ᶠ x : ℝ in Filter.atTop,
      |Real.log (deriv campbellF x) / Real.log x - 1| ≤ Real.log 181 / Real.log x := by
    rw [Filter.eventually_atTop]
    refine ⟨100, fun x hx => ?_⟩
    have hx100 : (100 : ℝ) ≤ x := hx
    have h1x : (1 : ℝ) < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos h1x
    have hlogxne : Real.log x ≠ 0 := ne_of_gt hlogx
    have hfloor : (100 : ℕ) ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx100)
    have hk2 : 2 ≤ Nat.log 10 ⌊x⌋₊ := by
      have hmono : Nat.log 10 100 ≤ Nat.log 10 ⌊x⌋₊ := Nat.log_mono_right hfloor
      have h100 : Nat.log 10 100 = 2 := by decide
      omega
    have h1pow : (10 : ℕ) ^ Nat.log 10 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
      Nat.pow_log_le_self 10 (show ⌊x⌋₊ ≠ 0 by omega)
    have h2pow : ⌊x⌋₊ < (10 : ℕ) ^ (Nat.log 10 ⌊x⌋₊ + 1) :=
      Nat.lt_pow_succ_log_self (by decide) ⌊x⌋₊
    have hx1 : (10 : ℝ) ^ Nat.log 10 ⌊x⌋₊ ≤ x := by
      have hcast : ((10 ^ Nat.log 10 ⌊x⌋₊ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := Nat.cast_le.mpr h1pow
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      have h := hcast.trans hfl
      exact_mod_cast h
    have hx2 : x < (10 : ℝ) ^ (Nat.log 10 ⌊x⌋₊ + 1) := by
      have hle : ⌊x⌋₊ + 1 ≤ (10 : ℕ) ^ (Nat.log 10 ⌊x⌋₊ + 1) := h2pow
      have hlt : (⌊x⌋₊ : ℝ) + 1 ≤ ((10 ^ (Nat.log 10 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast hle
      have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h := hfl.trans_le hlt
      exact_mod_cast h
    have habs := tendsto_log_deriv_campbellF_div_log.abs_log_deriv_sub _ hk2 x hx1 hx2
    have hdecomp : Real.log (deriv campbellF x) / Real.log x - 1
        = (Real.log (deriv campbellF x) - Real.log x) / Real.log x := by
      rw [sub_div, div_self hlogxne]
    rw [hdecomp, abs_div, abs_of_pos hlogx, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right habs (le_of_lt (inv_pos.mpr hlogx))
  have hC0 : Filter.Tendsto (fun x : ℝ => Real.log 181 / Real.log x) Filter.atTop (nhds 0) := by
    have h :=
      Filter.Tendsto.const_mul (Real.log 181) Real.tendsto_log_atTop.inv_tendsto_atTop
    simpa [div_eq_mul_inv, Pi.inv_apply] using h
  have h1c : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hg : Filter.Tendsto (fun x : ℝ => 1 - Real.log 181 / Real.log x) Filter.atTop
      (nhds 1) := by
    simpa using h1c.sub hC0
  have hh : Filter.Tendsto (fun x : ℝ => 1 + Real.log 181 / Real.log x) Filter.atTop
      (nhds 1) := by
    simpa using h1c.add hC0
  have hle1 : ∀ᶠ x : ℝ in Filter.atTop,
      1 - Real.log 181 / Real.log x ≤ Real.log (deriv campbellF x) / Real.log x := by
    refine key.mono fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    linarith
  have hle2 : ∀ᶠ x : ℝ in Filter.atTop,
      Real.log (deriv campbellF x) / Real.log x ≤ 1 + Real.log 181 / Real.log x := by
    refine key.mono fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := abs_le.mp hx
    linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hg hh hle1 hle2

end

end MetaMathlibExt
