/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Order.Filter.Extr

/-!
# Critical interaction for convexity of the regular solution

## Main results

`Domains.Chemistry.regularSolution_convexity_threshold` characterizes convexity,
strict convexity, chemical-potential increase and voltage decrease for positive
Boltzmann constant, temperature and charge magnitude. It also identifies the minimum
curvature, its unique zero at criticality, supercritical instability and the critical
temperature condition. The proof combines the regular-solution derivative and convexity
results with derivative sign restrictions for monotone and antitone functions.

Source: MIT Student (and M. Z. Bazant), *10.626 Electrochemical Energy Systems*, MIT
OpenCourseWare (2014), Lecture 11, §§1.2 and 1.4, Eqs. (1)–(4) and (8),
https://ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/.

Source: M. Z. Bazant, *Theory of Chemical Kinetics and Charge Transfer Based on Nonequilibrium
Thermodynamics*, Acc. Chem. Res. 46 (2013), 1144–1160, discussion after Eq. (60) in
https://arxiv.org/abs/1208.1587v5, https://doi.org/10.1021/ar300145c.
-/

public section

open Set Filter
open scoped Topology

namespace Domains.Chemistry

open Domains.Chemistry.Thermodynamics.RegularSolutionIntercalation

/-- **The regular-solution free energy is convex exactly when $\Omega\le 2k_BT$.**

On $0<x<1$, $g'(x)=\mu(x)$ and $g''(x)=-2\Omega+k_BT/[x(1-x)]$. For `k_B > 0`, `T > 0`
and real `Ω`, the curvature of the per-site free energy on `(0,1)` attains its minimum
`4 k_B T - 2 Ω` at half filling. The threshold `Ω ≤ 2 k_B T` is equivalent to convexity
on `[0,1]`, strict increase of the chemical potential on `(0,1)`, and strict decrease of
the homogeneous-branch voltage `V₀ - μ/e` on `(0,1)`, with positive charge magnitude `e`
and arbitrary reference voltage `V₀`. At and below threshold the free energy is strictly
convex; at equality its interior curvature vanishes exactly at half filling. Above threshold,
curvature is negative near half filling, the free energy is not convex on `[0,1]`, and the
chemical potential is not monotone in either direction on `(0,1)`. Here local instability to
composition fluctuations means this negative-curvature criterion. For `Ω > 0`, the threshold is
`T ≥ T_c = Ω/(2 k_B)`. Free energy uses the model's endpoint convention `0 log 0 = 0`;
chemical-potential and curvature claims concern only interior fillings.

Source: MIT Student (and M. Z. Bazant), *10.626 Electrochemical Energy Systems*, MIT
OpenCourseWare (2014), Lecture 11, §§1.2 and 1.4, Eqs. (1)–(4) and (8),
https://ocw.mit.edu/courses/chemical-engineering/10-626-electrochemical-energy-systems-spring-2014/.

Source: M. Z. Bazant, *Theory of Chemical Kinetics and Charge Transfer Based on Nonequilibrium
Thermodynamics*, Acc. Chem. Res. 46 (2013), 1144–1160, discussion after Eq. (60) in
https://arxiv.org/abs/1208.1587v5, https://doi.org/10.1021/ar300145c. -/
public theorem regularSolution_convexity_threshold (Ω k_B T V₀ e : ℝ)
    (hk : 0 < k_B) (hT : 0 < T) (he : 0 < e) :
    let g : ℝ → ℝ := freeEnergy Ω k_B T
    let μ : ℝ → ℝ := chemPot Ω k_B T
    let V : ℝ → ℝ := fun x ↦ V₀ - μ x / e
    (∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt g (μ x) x ∧
      deriv (deriv g) x = -2 * Ω + k_B * T / (x * (1 - x))) ∧
    ((1 / 2 : ℝ) ∈ Ioo 0 1 ∧
      deriv (deriv g) (1 / 2) = 4 * k_B * T - 2 * Ω ∧
      IsMinOn (deriv (deriv g)) (Ioo 0 1) (1 / 2)) ∧
    (Ω ≤ 2 * k_B * T ↔ ConvexOn ℝ (Icc 0 1) g) ∧
    (Ω ≤ 2 * k_B * T ↔ StrictMonoOn μ (Ioo 0 1)) ∧
    (Ω ≤ 2 * k_B * T ↔ StrictAntiOn V (Ioo 0 1)) ∧
    (Ω ≤ 2 * k_B * T → StrictConvexOn ℝ (Icc 0 1) g) ∧
    (Ω = 2 * k_B * T →
      ∀ x ∈ Ioo (0 : ℝ) 1, deriv (deriv g) x = 0 ↔ x = 1 / 2) ∧
    (2 * k_B * T < Ω →
      (∀ᶠ x : ℝ in 𝓝 (1 / 2), x ∈ Ioo 0 1 ∧ deriv (deriv g) x < 0) ∧
      ¬ ConvexOn ℝ (Icc 0 1) g ∧
      (¬ MonotoneOn μ (Ioo 0 1) ∧ ¬ AntitoneOn μ (Ioo 0 1))) ∧
    (0 < Ω → (Ω ≤ 2 * k_B * T ↔ Ω / (2 * k_B) ≤ T)) := by
  dsimp only
  have hkT := mul_pos hk hT
  have hm : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hd (x : ℝ) (hx : x ∈ Ioo 0 1) :
      deriv (deriv (freeEnergy Ω k_B T)) x = deriv (chemPot Ω k_B T) x :=
    (deriv_deriv_freeEnergy Ω k_B T hx).trans (hasDerivAt_chemPot Ω k_B T hx).deriv.symm
  have hhalf : deriv (deriv (freeEnergy Ω k_B T)) (1 / 2) =
      4 * k_B * T - 2 * Ω := (hd _ hm).trans (deriv_chemPot_half Ω k_B T)
  have hthreshold (h : MonotoneOn (chemPot Ω k_B T) (Ioo 0 1)) : Ω ≤ 2 * k_B * T := by
    have hn := h.derivWithin_nonneg (x := 1 / 2)
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hm), deriv_chemPot_half] at hn
    linarith
  have hconv : Ω ≤ 2 * k_B * T ↔ ConvexOn ℝ (Icc 0 1) (freeEnergy Ω k_B T) := by
    refine ⟨fun h ↦ (strictConvexOn_freeEnergy_Icc hkT h).convexOn, ?_⟩
    intro h
    by_contra hn
    exact not_convexOn_freeEnergy_of_supercritical (not_le.mp hn) Subset.rfl hm
      (h.subset Ioo_subset_Icc_self (convex_Ioo 0 1))
  have hmono : Ω ≤ 2 * k_B * T ↔ StrictMonoOn (chemPot Ω k_B T) (Ioo 0 1) :=
    ⟨strictMonoOn_chemPot hkT, fun h ↦ hthreshold h.monotoneOn⟩
  have hvoltage : StrictMonoOn (chemPot Ω k_B T) (Ioo 0 1) ↔
      StrictAntiOn (fun x ↦ V₀ - chemPot Ω k_B T x / e) (Ioo 0 1) := by
    constructor
    · intro h a ha b hb hab
      exact sub_lt_sub_left ((div_lt_div_iff_of_pos_right he).mpr (h ha hb hab)) V₀
    · intro h a ha b hb hab
      have hlt : chemPot Ω k_B T a / e < chemPot Ω k_B T b / e := by
        linarith [h ha hb hab]
      exact (div_lt_div_iff_of_pos_right he).mp hlt
  refine ⟨fun x hx ↦ ⟨hasDerivAt_freeEnergy Ω k_B T hx,
    deriv_deriv_freeEnergy Ω k_B T hx⟩, ⟨hm, hhalf, ?_⟩, hconv, hmono,
    hmono.trans hvoltage, strictConvexOn_freeEnergy_Icc hkT, ?_, ?_,
    fun _ ↦ threshold_iff_criticalTemperature_le hk⟩
  · rw [isMinOn_iff]
    intro x hx
    rw [hhalf, hd x hx]
    exact deriv_chemPot_half_le Ω hkT hx
  · intro hΩ x hx
    constructor
    · intro hz
      by_contra hne
      have hp := deriv_chemPot_half_lt Ω hkT hx hne
      rw [← hd x hx, hz, hΩ] at hp
      linarith
    · rintro rfl
      rw [hhalf, hΩ]
      ring
  · intro hΩ
    have hmem : ∀ᶠ x : ℝ in 𝓝 (1 / 2), x ∈ Ioo 0 1 := isOpen_Ioo.mem_nhds hm
    refine ⟨hmem.and (curvature_neg_near_half hΩ),
      fun h ↦ (not_le_of_gt hΩ) (hconv.mpr h),
      fun h ↦ (not_le_of_gt hΩ) (hthreshold h), ?_⟩
    intro hanti
    have hΩpos : 0 < Ω := lt_trans (by positivity : 0 < 2 * k_B * T) hΩ
    let x := k_B * T / (4 * Ω)
    have hxpos : 0 < x := div_pos hkT (by positivity)
    have hxlt : x < 1 := (div_lt_one (by positivity : 0 < 4 * Ω)).mpr (by linarith)
    have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hxpos, hxlt⟩
    have hn := hanti.derivWithin_nonpos (x := x)
    rw [derivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx),
      (hasDerivAt_chemPot Ω k_B T hx).deriv] at hn
    have hdiv : k_B * T / (x * (1 - x)) ≤ 2 * Ω := by linarith
    have hb := (div_le_iff₀ (mul_pos hxpos (sub_pos.mpr hxlt))).mp hdiv
    have hxmul : 4 * Ω * x = k_B * T := mul_div_cancel₀ _ (by positivity)
    have heq : 2 * Ω * (x * (1 - x)) = k_B * T / 2 * (1 - x) := by
      calc
        2 * Ω * (x * (1 - x)) = (4 * Ω * x) / 2 * (1 - x) := by ring
        _ = k_B * T / 2 * (1 - x) := by rw [hxmul]
    rw [heq] at hb
    nlinarith [mul_pos hkT hxpos]

end Domains.Chemistry
