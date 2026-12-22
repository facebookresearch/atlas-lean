/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.GallagerExponent
public import MathlibExt.InformationTheory.SymmetricChannelCapacity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

public section

open Set Filter Topology
open scoped BigOperators ENNReal
open MathlibExt.InformationTheory.GallagerExponent

namespace InformationTheory

private theorem bec_raw_formula (ε : ℝ≥0∞) (hε : ε ≤ 1)
    (p : PMF Bool) {z : ℝ} (hz : 0 ≤ z) :
    gallagerE0 p (erasureChannel ε hε) z =
      -Real.log (ε.toReal + (1 - ε.toReal) * ∑ x, (p x).toReal ^ (1 + z)) := by
  classical
  let W := erasureChannel (α := Bool) ε hε
  let t := 1 + z
  have ht : 0 < t := by dsimp [t]; linarith
  have hi : 0 < 1 / t := one_div_pos.mpr ht
  have hk : (1 - ε).toReal = 1 - ε.toReal := by
    rw [ENNReal.toReal_sub_of_le hε ENNReal.one_ne_top, ENNReal.toReal_one]
  have hkn : 0 ≤ 1 - ε.toReal := hk ▸ ENNReal.toReal_nonneg
  have cancel (c : ℝ) (hc : 0 ≤ c) : (c ^ (1 / t)) ^ t = c := by
    rw [← Real.rpow_mul hc, show (1 / t) * t = 1 by field_simp [ht.ne'], Real.rpow_one]
  have hn : gallagerInner p W z none = ε.toReal ^ (1 / t) := by
    simp only [gallagerInner, W, erasureChannel_none, ← Finset.sum_mul,
      sum_toReal_eq_one, one_mul, t]
  have hs (b : Bool) :
      gallagerInner p W z (some b) = (p b).toReal * (1 - ε.toReal) ^ (1 / t) := by
    unfold gallagerInner
    rw [Finset.sum_eq_single b]
    · simp [W, erasureChannel_some, hk, t]
    · intro a _ hab
      change (p a).toReal * ((erasureChannel ε hε a) (some b)).toReal ^ (1 / t) = 0
      rw [erasureChannel_some, ite_eq_right (Ne.symm hab), ENNReal.toReal_zero,
        Real.zero_rpow hi.ne', mul_zero]
    · simp
  have hn' : (gallagerInner p W z none) ^ t = ε.toReal := by
    rw [hn, cancel _ ENNReal.toReal_nonneg]
  have hs' (b : Bool) :
      (gallagerInner p W z (some b)) ^ t = (1 - ε.toReal) * (p b).toReal ^ t := by
    rw [hs, Real.mul_rpow ENNReal.toReal_nonneg (Real.rpow_nonneg hkn _), cancel _ hkn]
    ring
  change -Real.log (∑ y, (gallagerInner p W z y) ^ t) = _
  rw [Fintype.sum_option]
  rw [hn']; simp_rw [hs']; rw [← Finset.mul_sum]

private theorem fair_power (z : ℝ) :
    2 * (1 / 2 : ℝ) ^ (1 + z) = Real.exp (-(z * Real.log 2)) := by
  calc
    _ = (1 / 2 : ℝ) ^ z := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), Real.rpow_one]
      ring
    _ = _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
      congr 1; ring

private theorem binary_power_lower (p : PMF Bool) {z : ℝ} (hz : 0 ≤ z) :
    2 * (1 / 2 : ℝ) ^ (1 + z) ≤ ∑ b, (p b).toReal ^ (1 + z) := by
  have hc : ConvexOn ℝ (Ici 0) (fun x : ℝ => x ^ (1 + z)) := convexOn_rpow (by linarith)
  have hj := hc.2
    (show (p false).toReal ∈ Ici 0 from ENNReal.toReal_nonneg)
    (show (p true).toReal ∈ Ici 0 from ENNReal.toReal_nonneg)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hj
  have hsum := sum_toReal_eq_one p
  rw [Fintype.sum_bool] at hsum
  have hav : (1 / 2 : ℝ) * (p false).toReal + (1 / 2 : ℝ) * (p true).toReal = 1 / 2 := by
    linarith
  rw [hav] at hj
  rw [Fintype.sum_bool]
  linarith only [hj]

private noncomputable def den (e z : ℝ) : ℝ :=
  1 - e + e * Real.exp (z * Real.log 2)

private noncomputable def curve (e z : ℝ) : ℝ :=
  z * Real.log 2 - Real.log (den e z)

private theorem den_pos {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ 1) (z : ℝ) :
    0 < den e z := by
  by_cases h : e = 1
  · simpa [den, h] using Real.exp_pos (z * Real.log 2)
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr (lt_of_le_of_ne h₁ h))
      (mul_nonneg h₀ (Real.exp_pos _).le)

private theorem curve_eq {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ 1) (z : ℝ) :
    curve e z = -Real.log (e + (1 - e) * Real.exp (-(z * Real.log 2))) := by
  let a := z * Real.log 2
  have hfac : e + (1 - e) * Real.exp (-a) = Real.exp (-a) * den e z := by
    have hcancel : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    change _ = Real.exp (-a) * (1 - e + e * Real.exp a)
    calc
      _ = (1 - e) * Real.exp (-a) + e * (Real.exp (-a) * Real.exp a) := by
        rw [hcancel]; ring
      _ = _ := by ring
  change a - Real.log (den e z) = -Real.log (e + (1 - e) * Real.exp (-a))
  rw [hfac, Real.log_mul (Real.exp_pos _).ne' (den_pos h₀ h₁ z).ne', Real.log_exp]
  ring

private theorem input_max (ε : ℝ≥0∞) (hε : ε ≤ 1) {z : ℝ} (hz : 0 ≤ z) :
    (∀ p : PMF Bool, gallagerE0 p (erasureChannel ε hε) z ≤ curve ε.toReal z) ∧
    gallagerE0 (PMF.uniformFintype Bool) (erasureChannel ε hε) z = curve ε.toReal z := by
  let e := ε.toReal
  have he₀ : 0 ≤ e := ENNReal.toReal_nonneg
  have he₁ : e ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hε)
  have hpos : 0 < e + (1 - e) * Real.exp (-(z * Real.log 2)) := by
    rcases he₀.eq_or_lt with h | h
    · rw [← h]; simp [Real.exp_pos]
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.mpr he₁) (Real.exp_pos _).le)
  constructor
  · intro p
    rw [bec_raw_formula ε hε p hz, curve_eq he₀ he₁]
    apply neg_le_neg
    apply Real.log_le_log hpos
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr he₁)
    rw [← fair_power]
    exact binary_power_lower p hz
  · have hu (b : Bool) : ((PMF.uniformFintype Bool) b).toReal = 1 / 2 := by
      norm_num [PMF.uniformFintype_apply, ENNReal.toReal_inv]
    rw [bec_raw_formula ε hε _ hz, curve_eq he₀ he₁, Fintype.sum_bool]
    simp only [hu, ← two_mul, fair_power]
    rfl

private noncomputable def objective (e R z : ℝ) : ℝ := curve e z - z * R

private theorem objective_deriv {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ 1) (R z : ℝ) :
    HasDerivAt (objective e R) ((1 - e) * Real.log 2 / den e z - R) z := by
  have hx : HasDerivAt (fun t : ℝ => t * Real.log 2) (Real.log 2) z := by
    simpa using (hasDerivAt_id z).mul_const (Real.log 2)
  have hd : HasDerivAt (den e) (e * (Real.exp (z * Real.log 2) * Real.log 2)) z := by
    change HasDerivAt (fun t : ℝ => 1 - e + e * Real.exp (t * Real.log 2)) _ z
    simpa only [Function.comp_def] using
      ((((Real.hasDerivAt_exp _).comp z hx).const_mul e).const_add (1 - e))
  have hR : HasDerivAt (fun t : ℝ => t * R) R z := by
    simpa using (hasDerivAt_id z).mul_const R
  have h := (hx.sub (hd.log (den_pos h₀ h₁ z).ne')).sub hR
  convert h using 1
  · rfl
  · field_simp [(den_pos h₀ h₁ z).ne']
    unfold den
    ring

private theorem endpoint_iff {e : ℝ} (h₀ : 0 ≤ e) (h₁ : e ≤ 1) (R : ℝ) :
    (∀ z ∈ Icc (0 : ℝ) 1, objective e R z ≤ objective e R 1) ↔
      R ≤ (1 - e) * Real.log 2 / (1 + e) := by
  have hd1 : den e 1 = 1 + e := by
    simp [den, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; ring
  constructor
  · intro h
    have hs := (objective_deriv h₀ h₁ R 1).tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)
    have hpos : 0 ≤ (1 - e) * Real.log 2 / den e 1 - R := by
      apply ge_of_tendsto hs
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with z hz
      rw [slope_def_field]
      exact div_nonneg_of_nonpos
        (sub_nonpos.mpr (h z ⟨hz.1.le, hz.2.le⟩)) (sub_nonpos.mpr hz.2.le)
    rw [hd1] at hpos
    linarith
  · intro h
    have hmono : MonotoneOn (objective e R) (Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro z _
        exact (objective_deriv h₀ h₁ R z).continuousAt.continuousWithinAt
      · intro z _
        exact (objective_deriv h₀ h₁ R z).differentiableAt.differentiableWithinAt
      · intro z hz
        have hz' : z ∈ Icc (0 : ℝ) 1 := interior_subset hz
        have hden : den e z ≤ den e 1 := by
          apply add_le_add_right
          apply mul_le_mul_of_nonneg_left _ h₀
          exact Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hz'.2 (Real.log_pos one_lt_two).le)
        have hnum : 0 ≤ (1 - e) * Real.log 2 :=
          mul_nonneg (sub_nonneg.mpr h₁) (Real.log_pos one_lt_two).le
        have hf := div_le_div_of_nonneg_left hnum (den_pos h₀ h₁ z) hden
        rw [hd1] at hf
        rw [(objective_deriv h₀ h₁ R z).deriv]
        exact sub_nonneg.mpr (h.trans hf)
    intro z hz
    exact hmono hz ⟨zero_le_one, le_rfl⟩ hz.2

/-- **Critical rate of the binary erasure channel's random-coding bound.**
Let $e$, with $0\le e\le1$ (both endpoints allowed), be the erasure probability
of the binary erasure channel: each transmitted bit is erased with probability $e$
and is otherwise received as the transmitted bit. For every $\rho\ge0$, every input
law $p$ on the two bits satisfies $E_0(\rho,p)\le-\log(e+(1-e)2^{-\rho})$, with
equality for the fair input. For every real rate $R$, the fair input together with
$\rho=1$ attains the maximum of $E_0(\rho,p)-\rho R$ over all input laws $p$ and
all $0\le\rho\le1$ if and only if $R\le (1-e)\log(2)/(1+e)$. This asserts
attainment at $\rho=1$, not that $\rho=1$ is the only maximizer. Rates and
exponents use natural logarithms.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*,
author edition of August 16, 2024,
§22.4, p. 431, definition of $E_0$, and p. 432, (22.13) and the discussion
of the critical rate immediately following it. The source describes the
general endpoint regime. The binary erasure formula and explicit threshold
are proved here; no operational reliability exponent is asserted.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem erasure_gallager_critical_rate (ε : ℝ≥0∞) (hε : ε ≤ 1) :
    let W := erasureChannel (α := Bool) ε hε
    let u := PMF.uniformFintype Bool
    let e := ε.toReal
    let F := fun z : ℝ => -Real.log (e + (1 - e) * Real.exp (-(z * Real.log 2)))
    (∀ z : ℝ, 0 ≤ z →
      (∀ p : PMF Bool, gallagerE0 p W z ≤ F z) ∧ gallagerE0 u W z = F z) ∧
    (∀ R : ℝ, (∀ z ∈ Icc (0 : ℝ) 1, ∀ p : PMF Bool,
      gallagerE0 p W z - z * R ≤ gallagerE0 u W 1 - R) ↔
      R ≤ (1 - e) * Real.log 2 / (1 + e)) := by
  classical
  have he₀ : 0 ≤ ε.toReal := ENNReal.toReal_nonneg
  have he₁ : ε.toReal ≤ 1 :=
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hε)
  have h1 := (input_max ε hε (z := 1) zero_le_one).2
  constructor
  · intro z hz
    simpa only [curve_eq he₀ he₁ z] using input_max ε hε hz
  · intro R
    constructor
    · intro h
      apply (endpoint_iff he₀ he₁ R).mp
      intro z hz
      have hh := h z hz (PMF.uniformFintype Bool)
      rw [(input_max ε hε hz.1).2, h1] at hh
      simpa only [objective, one_mul] using hh
    · intro h z hz p
      have hh := (endpoint_iff he₀ he₁ R).mpr h z hz
      have hbound := (input_max ε hε hz.1).1 p
      rw [h1]
      change curve ε.toReal z - z * R ≤ curve ε.toReal 1 - 1 * R at hh
      linarith only [hh, hbound]

end InformationTheory
