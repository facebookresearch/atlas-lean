/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Dynamics.EquilibriumStability
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import MathlibExt.Analysis.ODE.LyapunovStability
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.Ring.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp


/-!
# Filament-angle bistability of a planar lamellipodium

The physical angle interval, torque, angular and edge equations, and stability predicate are
`WantedExt.Biology.FilamentAngleBistabilityWanted.angleDomain`,
`WantedExt.Biology.FilamentAngleBistabilityWanted.twistingTorque`,
`WantedExt.Biology.FilamentAngleBistabilityWanted.angleField`,
`WantedExt.Biology.FilamentAngleBistabilityWanted.IsAngleSolution`,
`WantedExt.Biology.FilamentAngleBistabilityWanted.IsAsymptoticallyStable`,
`WantedExt.Biology.FilamentAngleBistabilityWanted.edgeVelocity`, and
`WantedExt.Biology.FilamentAngleBistabilityWanted.IsEdgeSolution`.

The hypotheses require positive cross-link stiffness, drag and length, the strict ordering
`0 < φ₀ < φBar < π`, the displayed myosin-stiffness inequality, and a multiplier continuous
and strictly positive on the physical interval.

## Main results

* `WantedExt.Biology.FilamentAngleBistabilityWanted.filament_angle_bistability` states the
  three simple torque zeros, four stationary angles under small force imbalance, forward
  existence, the stability and instability conclusions, and affine edge motion.

The proof splits the torque at its activation threshold, uses IVT and Vieta's formula,
and keeps all strict inequalities under a single force bound. A Lipschitz extension yields
the angular trajectory with multiplier `1`; an inverse integral supplies the positive
continuous multiplier. Local factor bounds give trapping, exponential decay and instability.
The edge equation is integrated by equality of right derivatives.

Private proof components:

* `WantedExt.Biology.FilamentAngleBistabilityWanted.quadratic_roots`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.negative_point`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.torque_below`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.torque_above`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.torque_roots`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.torque_deriv_above`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.torque_deriv_factor`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.torque_negative`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.unperturbed`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.perturbed_roots`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.edge_motion`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.trap`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.stable_of_bound`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.positive_coefficient`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.stable_of_factor`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.unstable_of_bound`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.unstable_of_factor`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.time_change`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.scaled_exists`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.angle_exists`.
* `WantedExt.Biology.FilamentAngleBistabilityWanted.equilibrium_dynamics`.

## References

S. Hirsch, A. Manhart and C. Schmeiser, "Mathematical modeling of myosin induced
bistability of lamellipodial fragments", Journal of Mathematical Biology 74 (2017), 1–22,
Lemma 1 and Theorem 2, https://doi.org/10.1007/s00285-016-1008-2.
-/

@[expose] public section

namespace WantedExt.Biology.FilamentAngleBistabilityWanted

open MathlibExt.Dynamics.EquilibriumStability
open Set
open scoped Topology

/-- The closed interval `[0, π/2]` of physical filament angles `ω`; the crossing angle of the
two filament families is `π - 2ω`. -/
noncomputable def angleDomain : Set ℝ := Set.Icc 0 (Real.pi / 2)

/-- The twisting torque `h(ω) = μ_T (π - 2ω - φ₀) - 2ω μ̄_TM (π - 2ω - φ̄)₊`: the cross-link
torque minus the angle-selective myosin torque, where `x₊ = max(x, 0)`. -/
noncomputable def twistingTorque (μT μTM φ₀ φBar ω : ℝ) : ℝ :=
  μT * (Real.pi - 2 * ω - φ₀) -
    2 * ω * μTM * max (Real.pi - 2 * ω - φBar) 0

/-- The angular vector field `F(ω) = m(ω) cos ω ((f_stress - f_mem)/4 + h(ω))`, where `h` is
`twistingTorque` and `m` is any multiplier; positivity of `m` is a hypothesis of the theorem,
not part of the definition. -/
noncomputable def angleField (m : ℝ → ℝ) (μT μTM φ₀ φBar fStress fMem ω : ℝ) : ℝ :=
  m ω * Real.cos ω * ((fStress - fMem) / 4 + twistingTorque μT μTM φ₀ φBar ω)

/-- `p` is a forward solution of `ω' = F(ω)` in the physical interval: for every `t ≥ 0`,
`p(t) ∈ [0, π/2]` and `p'(t) = F(p(t))`, the derivative at `t = 0` taken from the right. -/
def IsAngleSolution (F : ℝ → ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → p t ∈ angleDomain ∧ HasDerivWithinAt p (F (p t)) (Set.Ici 0) t

/-- Asymptotic stability of the angle `a` relative to `[0, π/2]`: `a` is Lyapunov stable for the
solutions of `ω' = F(ω)` that stay in `[0, π/2]` (`IsAngleSolution F`), and for some `r > 0`
every such solution starting in `[0, π/2] ∩ (a - r, a + r)` converges to `a`. -/
def IsAsymptoticallyStable (F : ℝ → ℝ) (a : ℝ) : Prop :=
  IsLyapunovStable (IsAngleSolution F) a angleDomain ∧
    ∃ r : ℝ, 0 < r ∧ IsGloballyAttracting (IsAngleSolution F) a
      (angleDomain ∩ Set.Ioo (a - r) (a + r))

/-- The normal edge velocity `v sin ω - (f_stress + f_mem) / (μ_A L)` in the planar reduction. -/
noncomputable def edgeVelocity (v μA L fStress fMem ω : ℝ) : ℝ :=
  v * Real.sin ω - (fStress + fMem) / (μA * L)

/-- `y` follows the edge equation along the angular trajectory `p`: for every `t ≥ 0`,
`y'(t) = v sin p(t) - (f_stress + f_mem) / (μ_A L)`, the derivative at `t = 0` taken from the
right. -/
def IsEdgeSolution (v μA L fStress fMem : ℝ) (p y : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt y (edgeVelocity v μA L fStress fMem (p t)) (Set.Ici 0) t

private theorem quadratic_roots (a b c u z : ℝ) (ha : 0 < a) (hz : 0 < z)
    (hzu : z < u) (hc : 0 < c) (hzq : a * z ^ 2 - b * z + c < 0)
    (huq : 0 < a * u ^ 2 - b * u + c) :
    ∃ r₂ r₃ : ℝ, r₂ < u ∧ r₃ < r₂ ∧ 0 < r₃ ∧
      ∀ x : ℝ, a * x ^ 2 - b * x + c = a * (x - r₃) * (x - r₂) := by
  have hq : ContinuousOn (fun x : ℝ => a * x ^ 2 - b * x + c) (Icc 0 z) := by
    fun_prop
  obtain ⟨r₃, hr₃, hroot⟩ := intermediate_value_Icc' hz.le hq
    (show (0 : ℝ) ∈ Icc (a * z ^ 2 - b * z + c)
      (a * (0 : ℝ) ^ 2 - b * 0 + c) from ⟨hzq.le, by simpa using hc.le⟩)
  have hr₃0 : 0 < r₃ := by
    rcases hr₃.1.eq_or_lt with h | h
    · subst r₃
      simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, sub_self, zero_add] at hroot
      linarith
    · exact h
  have hr₃z : r₃ < z := by
    rcases hr₃.2.eq_or_lt with h | h
    · subst r₃
      linarith
    · exact h
  have hmonic : r₃ * r₃ - b / a * r₃ + c / a = 0 := by
    field_simp
    nlinarith [hroot]
  obtain ⟨r₂, -, hsum, hprod⟩ := vieta_formula_quadratic hmonic
  have hb : b = a * (r₃ + r₂) := by
    rw [hsum, mul_div_cancel₀ b ha.ne']
  have hcc : c = a * (r₃ * r₂) := by
    rw [hprod, mul_div_cancel₀ c ha.ne']
  have hfactor (x : ℝ) : a * x ^ 2 - b * x + c = a * (x - r₃) * (x - r₂) := by
    rw [hb, hcc]
    ring
  have hr₂z : z < r₂ := by
    rw [hfactor] at hzq
    have hp : 0 < a * (z - r₃) := mul_pos ha (sub_pos.mpr hr₃z)
    rcases mul_neg_iff.mp hzq with h | h
    · linarith [h.2]
    · linarith [h.1]
  have hr₂u : r₂ < u := by
    rw [hfactor] at huq
    have hp : 0 < a * (u - r₃) := mul_pos ha (by linarith)
    rcases mul_pos_iff.mp huq with h | h
    · linarith [h.2]
    · linarith [h.1]
  exact ⟨r₂, r₃, hr₂u, hr₃z.trans hr₂z, hr₃0, hfactor⟩
private theorem negative_point (T K A B : ℝ) (hT : 0 < T) (hB : 0 < B)
    (hAB : B < A)
    (hK : K / T > (2 * A - B + 2 * Real.sqrt (A * (A - B))) / B ^ 2) :
    0 < K ∧ ∃ z : ℝ, 0 < z ∧ z < B / 2 ∧
      T * (A - 2 * z) - 2 * z * K * (B - 2 * z) < 0 := by
  let s := Real.sqrt (A * (A - B))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = A * (A - B) := Real.sq_sqrt (mul_nonneg (hB.trans hAB).le (sub_pos.mpr hAB).le)
  have hsA : s < A := by nlinarith
  have hsC : A - B < s := by nlinarith
  have hKK : T * (2 * A - B + 2 * s) < K * B ^ 2 := by
    have h := (div_lt_div_iff₀ (sq_pos_of_pos hB) hT).mp hK
    dsimp [s] at ⊢
    nlinarith [h]
  have hKpos : 0 < K := by
    have hp : 0 < T * (2 * A - B + 2 * s) := mul_pos hT (by linarith)
    nlinarith [sq_nonneg B]
  refine ⟨hKpos, (A - s) / 2, by linarith, by linarith, ?_⟩
  have hden : 0 < (A - s) * (s - (A - B)) := mul_pos (by linarith) (by linarith)
  have hid : (2 * A - B + 2 * s) * ((A - s) * (s - (A - B))) = s * B ^ 2 := by
    calc
      _ = s * B ^ 2 + (2 * A - B - 2 * s) * (s ^ 2 - A * (A - B)) := by ring
      _ = s * B ^ 2 := by rw [hsq]; ring
  have hmul := mul_lt_mul_of_pos_right hKK hden
  have hneg : T * s < K * ((A - s) * (s - (A - B))) := by
    have he : T * (2 * A - B + 2 * s) * ((A - s) * (s - (A - B))) =
        T * s * B ^ 2 := by rw [mul_assoc, hid]; ring
    rw [he] at hmul
    nlinarith [sq_pos_of_pos hB]
  nlinarith [hneg]
private theorem torque_below (T K φ₀ φBar x : ℝ) (hx : x ≤ (Real.pi - φBar) / 2) :
    twistingTorque T K φ₀ φBar x =
      4 * K * x ^ 2 - 2 * (T + K * (Real.pi - φBar)) * x + T * (Real.pi - φ₀) := by
  rw [twistingTorque, max_eq_left (by linarith : 0 ≤ Real.pi - 2 * x - φBar)]
  ring
private theorem torque_above (T K φ₀ φBar x : ℝ) (hx : (Real.pi - φBar) / 2 ≤ x) :
    twistingTorque T K φ₀ φBar x = T * (Real.pi - 2 * x - φ₀) := by
  rw [twistingTorque, max_eq_right (by linarith : Real.pi - 2 * x - φBar ≤ 0)]
  ring
private theorem torque_roots (T K φ₀ φBar d z ω₁ : ℝ) (hT : 0 < T) (hK : 0 < K)
    (hz0 : 0 < z) (hzb : z < (Real.pi - φBar) / 2)
    (hq0 : 0 < T * (Real.pi - φ₀) + d)
    (hqb : 0 < T * (φBar - φ₀) + d)
    (hqz : d + twistingTorque T K φ₀ φBar z < 0)
    (hω₁ : (Real.pi - φBar) / 2 < ω₁)
    (hroot₁ : d + T * (Real.pi - 2 * ω₁ - φ₀) = 0) :
    ∃ ω₂ ω₃ : ℝ, ω₂ < (Real.pi - φBar) / 2 ∧ ω₃ < ω₂ ∧ 0 < ω₃ ∧
      (∀ x : ℝ, x ≤ (Real.pi - φBar) / 2 →
        d + twistingTorque T K φ₀ φBar x = 4 * K * (x - ω₃) * (x - ω₂)) ∧
      (∀ x : ℝ, d + twistingTorque T K φ₀ φBar x = 0 ↔
        x = ω₁ ∨ x = ω₂ ∨ x = ω₃) := by
  have hzq : 4 * K * z ^ 2 - 2 * (T + K * (Real.pi - φBar)) * z +
      (T * (Real.pi - φ₀) + d) < 0 := by
    rw [torque_below T K φ₀ φBar z hzb.le] at hqz
    linarith
  have hbq : 0 < 4 * K * ((Real.pi - φBar) / 2) ^ 2 -
      2 * (T + K * (Real.pi - φBar)) * ((Real.pi - φBar) / 2) +
      (T * (Real.pi - φ₀) + d) := by
    nlinarith [hqb]
  obtain ⟨ω₂, ω₃, hω₂, hω₃₂, hω₃0, hfactor⟩ := quadratic_roots
    (4 * K) (2 * (T + K * (Real.pi - φBar))) (T * (Real.pi - φ₀) + d)
    ((Real.pi - φBar) / 2) z (by positivity) hz0 hzb hq0 hzq hbq
  have hfac (x : ℝ) (hx : x ≤ (Real.pi - φBar) / 2) :
      d + twistingTorque T K φ₀ φBar x = 4 * K * (x - ω₃) * (x - ω₂) := by
    rw [torque_below T K φ₀ φBar x hx]
    linarith only [hfactor x]
  refine ⟨ω₂, ω₃, hω₂, hω₃₂, hω₃0, hfac, ?_⟩
  intro x
  by_cases hx : x ≤ (Real.pi - φBar) / 2
  · rw [hfac x hx, mul_eq_zero, mul_eq_zero]
    have h4K : 4 * K ≠ 0 := by positivity
    simp only [h4K, false_or, sub_eq_zero]
    constructor
    · intro h
      rcases h with h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    · rintro (rfl | rfl | rfl)
      · linarith
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rw [torque_above T K φ₀ φBar x (le_of_not_ge hx)]
    constructor
    · intro h
      left
      nlinarith [hroot₁]
    · rintro (rfl | rfl | rfl)
      · exact hroot₁
      · exact (hx hω₂.le).elim
      · exact (hx (hω₃₂.trans hω₂).le).elim
private theorem torque_deriv_above (T K φ₀ φBar x : ℝ)
    (hx : (Real.pi - φBar) / 2 < x) :
    HasDerivAt (twistingTorque T K φ₀ φBar) (-2 * T) x := by
  have hd : HasDerivAt (fun y : ℝ => T * (Real.pi - 2 * y - φ₀)) (-2 * T) x := by
    exact ((((hasDerivAt_const x Real.pi).sub ((hasDerivAt_id x).const_mul 2)).sub_const
      φ₀).const_mul T).congr_deriv (by ring)
  apply hd.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hx] with y hy
  exact torque_above T K φ₀ φBar y hy.le
private theorem torque_deriv_factor (T K φ₀ φBar d ω₂ ω₃ x : ℝ)
    (hx : x < (Real.pi - φBar) / 2)
    (hfac : ∀ y : ℝ, y ≤ (Real.pi - φBar) / 2 →
      d + twistingTorque T K φ₀ φBar y = 4 * K * (y - ω₃) * (y - ω₂)) :
    HasDerivAt (twistingTorque T K φ₀ φBar)
      (4 * K * ((x - ω₂) + (x - ω₃))) x := by
  have hd : HasDerivAt (fun y : ℝ => 4 * K * (y - ω₃) * (y - ω₂) - d)
      (4 * K * ((x - ω₂) + (x - ω₃))) x := by
    exact (((((hasDerivAt_id x).sub_const ω₃).const_mul (4 * K)).mul
      ((hasDerivAt_id x).sub_const ω₂)).sub_const d).congr_deriv (by dsimp; ring)
  apply hd.congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hx] with y hy
  linarith only [hfac y hy.le]
private theorem torque_negative (T K φ₀ φBar : ℝ) (hT : 0 < T)
    (hφ₀Bar : φ₀ < φBar) (hφBar : φBar < Real.pi)
    (hmyosin : K / T >
      (φBar + Real.pi - 2 * φ₀ +
        2 * Real.sqrt ((Real.pi - φ₀) * (φBar - φ₀))) / (Real.pi - φBar) ^ 2) :
    0 < K ∧ ∃ z : ℝ, 0 < z ∧ z < (Real.pi - φBar) / 2 ∧
      twistingTorque T K φ₀ φBar z < 0 := by
  have hcond : K / T > (2 * (Real.pi - φ₀) - (Real.pi - φBar) +
      2 * Real.sqrt ((Real.pi - φ₀) * ((Real.pi - φ₀) - (Real.pi - φBar)))) /
      (Real.pi - φBar) ^ 2 := by
    have he : (Real.pi - φ₀) - (Real.pi - φBar) = φBar - φ₀ := by ring
    rw [he]
    convert hmyosin using 1; ring
  obtain ⟨hK, z, hz0, hzb, hzq⟩ := negative_point T K (Real.pi - φ₀)
    (Real.pi - φBar) hT (by linarith) (by linarith) hcond
  have hqz : twistingTorque T K φ₀ φBar z < 0 := by
    rw [twistingTorque, max_eq_left (by linarith : 0 ≤ Real.pi - 2 * z - φBar)]
    nlinarith [hzq]
  exact ⟨hK, z, hz0, hzb, hqz⟩
private theorem unperturbed (T K φ₀ φBar : ℝ)
    (hT : 0 < T) (hφ₀ : 0 < φ₀) (hφ₀Bar : φ₀ < φBar) (hφBar : φBar < Real.pi)
    (hmyosin : K / T >
      (φBar + Real.pi - 2 * φ₀ +
        2 * Real.sqrt ((Real.pi - φ₀) * (φBar - φ₀))) / (Real.pi - φBar) ^ 2) :
    ∃ ω₁₀ ω₂₀ ω₃₀ : ℝ,
      ω₁₀ = (Real.pi - φ₀) / 2 ∧
      ω₁₀ < Real.pi / 2 ∧ (Real.pi - φBar) / 2 < ω₁₀ ∧
      ω₂₀ < (Real.pi - φBar) / 2 ∧ ω₃₀ < ω₂₀ ∧ 0 < ω₃₀ ∧
      (∀ ω ∈ Set.Ioo 0 (Real.pi / 2), twistingTorque T K φ₀ φBar ω = 0 ↔
        ω = ω₁₀ ∨ ω = ω₂₀ ∨ ω = ω₃₀) ∧
      (∃ d₁₀ : ℝ, d₁₀ ≠ 0 ∧ HasDerivAt (twistingTorque T K φ₀ φBar) d₁₀ ω₁₀) ∧
      (∃ d₂₀ : ℝ, d₂₀ ≠ 0 ∧ HasDerivAt (twistingTorque T K φ₀ φBar) d₂₀ ω₂₀) ∧
      (∃ d₃₀ : ℝ, d₃₀ ≠ 0 ∧ HasDerivAt (twistingTorque T K φ₀ φBar) d₃₀ ω₃₀) := by
  obtain ⟨hK, z, hz0, hzb, hzq⟩ := torque_negative T K φ₀ φBar hT hφ₀Bar hφBar hmyosin
  have hqz : 0 + twistingTorque T K φ₀ φBar z < 0 := by simpa using hzq
  obtain ⟨ω₂, ω₃, hω₂, hω₃₂, hω₃0, hfac, hzeros⟩ := torque_roots
    T K φ₀ φBar 0 z ((Real.pi - φ₀) / 2) hT hK hz0 hzb
    (by have := sub_pos.mpr (hφ₀Bar.trans hφBar); positivity)
    (by have := sub_pos.mpr hφ₀Bar; positivity) hqz (by linarith) (by ring)
  refine ⟨(Real.pi - φ₀) / 2, ω₂, ω₃, rfl, by linarith, by linarith,
    hω₂, hω₃₂, hω₃0, ?_, ?_, ?_, ?_⟩
  · intro ω _
    simpa only [zero_add] using hzeros ω
  · exact ⟨-2 * T, by nlinarith,
      torque_deriv_above T K φ₀ φBar _ (by linarith)⟩
  · refine ⟨4 * K * ((ω₂ - ω₂) + (ω₂ - ω₃)), ?_,
      torque_deriv_factor T K φ₀ φBar 0 ω₂ ω₃ ω₂ hω₂ hfac⟩
    have : 0 < 4 * K * ((ω₂ - ω₂) + (ω₂ - ω₃)) := by
      simpa using mul_pos (show 0 < 4 * K by positivity) (sub_pos.mpr hω₃₂)
    exact this.ne'
  · refine ⟨4 * K * ((ω₃ - ω₂) + (ω₃ - ω₃)), ?_,
      torque_deriv_factor T K φ₀ φBar 0 ω₂ ω₃ ω₃ (hω₃₂.trans hω₂) hfac⟩
    have : 4 * K * ((ω₃ - ω₂) + (ω₃ - ω₃)) < 0 := by
      simpa using mul_neg_of_pos_of_neg (show 0 < 4 * K by positivity)
        (sub_neg.mpr hω₃₂)
    exact this.ne

private theorem perturbed_roots (T K φ₀ φBar : ℝ)
    (hT : 0 < T) (hφ₀ : 0 < φ₀) (hφ₀Bar : φ₀ < φBar) (hφBar : φBar < Real.pi)
    (hmyosin : K / T >
      (φBar + Real.pi - 2 * φ₀ +
        2 * Real.sqrt ((Real.pi - φ₀) * (φBar - φ₀))) / (Real.pi - φBar) ^ 2)
    (m : ℝ → ℝ) (hmpos : ∀ x ∈ angleDomain, 0 < m x) :
    0 < K ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ fStress fMem : ℝ, |fStress - fMem| < ε →
      ∃ ω₁ ω₂ ω₃ : ℝ,
        ω₁ = (Real.pi - φ₀) / 2 + (fStress - fMem) / (8 * T) ∧
        ω₁ < Real.pi / 2 ∧ (Real.pi - φBar) / 2 < ω₁ ∧
        ω₂ < (Real.pi - φBar) / 2 ∧ ω₃ < ω₂ ∧ 0 < ω₃ ∧
        (∀ x ∈ angleDomain, angleField m T K φ₀ φBar fStress fMem x = 0 ↔
          x = Real.pi / 2 ∨ x = ω₁ ∨ x = ω₂ ∨ x = ω₃) ∧
        (∀ x : ℝ, x ≤ (Real.pi - φBar) / 2 →
          (fStress - fMem) / 4 + twistingTorque T K φ₀ φBar x =
            4 * K * (x - ω₃) * (x - ω₂)) := by
  obtain ⟨hK, z, hz0, hzb, hzq⟩ := torque_negative T K φ₀ φBar hT hφ₀Bar hφBar hmyosin
  let ρ := min (T * φ₀) (min (T * (φBar - φ₀))
    (min (T * (Real.pi - φ₀)) (-twistingTorque T K φ₀ φBar z)))
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (mul_pos hT hφ₀) (lt_min (mul_pos hT (sub_pos.mpr hφ₀Bar))
      (lt_min (mul_pos hT (sub_pos.mpr (hφ₀Bar.trans hφBar))) (neg_pos.mpr hzq)))
  refine ⟨hK, 4 * ρ, by positivity, ?_⟩
  intro fStress fMem hf
  let d := (fStress - fMem) / 4
  have hd : |d| < ρ := by
    dsimp [d]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by linarith)
  have hdφ₀ : |d| < T * φ₀ := hd.trans_le (min_le_left _ _)
  have hdBar : |d| < T * (φBar - φ₀) :=
    hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdA : |d| < T * (Real.pi - φ₀) :=
    hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdz : |d| < -twistingTorque T K φ₀ φBar z :=
    hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let ω₁ := (Real.pi - φ₀) / 2 + (fStress - fMem) / (8 * T)
  have hroot₁ : d + T * (Real.pi - 2 * ω₁ - φ₀) = 0 := by
    dsimp [d, ω₁]
    field_simp
    ring
  have hω₁top : ω₁ < Real.pi / 2 := by
    nlinarith [(abs_lt.mp hdφ₀).2, hroot₁]
  have hω₁Bar : (Real.pi - φBar) / 2 < ω₁ := by
    nlinarith [(abs_lt.mp hdBar).1, hroot₁]
  obtain ⟨ω₂, ω₃, hω₂, hω₃₂, hω₃0, hfac, hzeros⟩ := torque_roots
    T K φ₀ φBar d z ω₁ hT hK hz0 hzb
    (by linarith [(abs_lt.mp hdA).1]) (by linarith [(abs_lt.mp hdBar).1])
    (by linarith [(abs_lt.mp hdz).2]) hω₁Bar hroot₁
  refine ⟨ω₁, ω₂, ω₃, rfl, hω₁top, hω₁Bar, hω₂, hω₃₂, hω₃0, ?_, hfac⟩
  intro x hx
  by_cases hxtop : x = Real.pi / 2
  · simp [angleField, hxtop]
  · have hxc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by have := Real.pi_pos; change 0 ≤ x ∧ x ≤ Real.pi / 2 at hx; linarith,
        lt_of_le_of_ne hx.2 hxtop⟩
    simpa only [angleField, mul_eq_zero, (hmpos x hx).ne', hxc.ne', false_or, hxtop]
      using hzeros x
private theorem edge_motion (v μA L fStress fMem a : ℝ) (hμA : 0 < μA) (hL : 0 < L) :
    (∀ y₀ : ℝ, IsEdgeSolution v μA L fStress fMem (fun _ => a)
      (fun t => y₀ + edgeVelocity v μA L fStress fMem a * t)) ∧
    (∀ y : ℝ → ℝ, IsEdgeSolution v μA L fStress fMem (fun _ => a) y →
      ∀ t : ℝ, 0 ≤ t → y t = y 0 + edgeVelocity v μA L fStress fMem a * t) := by
  have hs : edgeVelocity v μA L fStress fMem a =
      (v * Real.sin a * (μA * L) - (fStress + fMem)) / (μA * L) := by
    unfold edgeVelocity
    field_simp [hμA.ne', hL.ne']
  constructor
  · intro y₀ t _
    rw [hs]
    simpa using (((hasDerivAt_id t).const_mul
      ((v * Real.sin a * (μA * L) - (fStress + fMem)) / (μA * L))).const_add y₀).hasDerivWithinAt
  · intro y hy t ht
    apply eq_of_has_deriv_right_eq (f' := fun _ => edgeVelocity v μA L fStress fMem a)
      (fun s hs => (hy s hs.1).mono (Ici_subset_Ici.mpr hs.1))
      (fun s _ => ?_) (fun s hs => (hy s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (by fun_prop) (by simp) t ⟨ht, le_rfl⟩
    simpa using (((hasDerivAt_id s).const_mul
      (edgeVelocity v μA L fStress fMem a)).const_add (y 0)).hasDerivWithinAt

private theorem trap (F : ℝ → ℝ) (a δ : ℝ) (hupper : F (a + δ) < 0)
    (hlower : 0 < F (a - δ)) (p : ℝ → ℝ) (hp : IsAngleSolution F p)
    (hp0 : |p 0 - a| < δ) (t : ℝ) (ht : 0 ≤ t) : |p t - a| ≤ δ := by
  have hpc : ContinuousOn p (Icc 0 t) := fun s hs =>
    (hp s hs.1).2.continuousWithinAt.mono Icc_subset_Ici_self
  have hu : p t ≤ a + δ := image_le_of_deriv_right_lt_deriv_boundary' hpc
    (fun s hs => (hp s hs.1).2.mono (Ici_subset_Ici.mpr hs.1))
    (B := fun _ => a + δ) (B' := fun _ => 0)
    (by linarith [(abs_lt.mp hp0).2]) continuousOn_const
    (fun s _ => hasDerivWithinAt_const s _ _) (fun s _ hs => by simpa [hs] using hupper)
    ⟨ht, le_rfl⟩
  have hl : -p t ≤ -a + δ := image_le_of_deriv_right_lt_deriv_boundary' hpc.neg
    (fun s hs => (hp s hs.1).2.neg.mono (Ici_subset_Ici.mpr hs.1))
    (B := fun _ => -a + δ) (B' := fun _ => 0)
    (by change -p 0 ≤ -a + δ; linarith [(abs_lt.mp hp0).1]) continuousOn_const
    (fun s _ => hasDerivWithinAt_const s _ _) (fun s _ hs => by
      change -p s = -a + δ at hs
      have he : p s = a - δ := by linarith
      simpa [he] using neg_neg_of_pos hlower) ⟨ht, le_rfl⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private theorem stable_of_bound (F : ℝ → ℝ) (a r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hphys : Icc (a - r) (a + r) ⊆ angleDomain)
    (hbound : ∀ x ∈ angleDomain, |x - a| ≤ r → (x - a) * F x ≤ -c * (x - a) ^ 2) :
    IsAsymptoticallyStable F a := by
  have htrap (δ : ℝ) (hδ : 0 < δ) (hδr : δ ≤ r) (p : ℝ → ℝ)
      (hp : IsAngleSolution F p) (hp0 : |p 0 - a| < δ) (t : ℝ) (ht : 0 ≤ t) :
      |p t - a| ≤ δ := by
    have hu := hbound (a + δ) (hphys ⟨by linarith, by linarith⟩)
      (by simpa [abs_of_pos hδ] using hδr)
    have hl := hbound (a - δ) (hphys ⟨by linarith, by linarith⟩)
      (by simpa [abs_of_pos hδ] using hδr)
    have hupper : F (a + δ) < 0 := by
      simp only [add_sub_cancel_left] at hu
      nlinarith [sq_pos_of_pos hδ]
    have hlower : 0 < F (a - δ) := by
      have he : a - δ - a = -δ := by ring
      rw [he] at hl
      nlinarith [sq_pos_of_pos hδ]
    exact trap F a δ hupper hlower p hp hp0 t ht
  constructor
  · intro ε hε
    let δ := min ε r / 2
    have hδ : 0 < δ := half_pos (lt_min hε hr)
    have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε r]
    have hδr : δ ≤ r := by dsimp [δ]; linarith [min_le_right ε r]
    exact ⟨δ, hδ, fun p hp _ hp0 t ht => (htrap δ hδ hδr p hp hp0 t ht).trans_lt hδε⟩
  · refine ⟨r / 2, half_pos hr, ?_⟩
    intro p hp hp0
    have hstart : |p 0 - a| < r / 2 := abs_lt.mpr ⟨by linarith [hp0.2.1], by linarith [hp0.2.2]⟩
    have hinside (t : ℝ) (ht : 0 ≤ t) : |p t - a| ≤ r :=
      (htrap (r / 2) (half_pos hr) (by linarith) p hp hstart t ht).trans (by linarith)
    have hVd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun t => (p t - a) ^ 2)
        (2 * (p t - a) * F (p t)) (Ici 0) t := by
      simpa using ((hp t ht).2.sub_const a).fun_pow 2
    have hV (t : ℝ) (ht : 0 ≤ t) : (p t - a) ^ 2 ≤
        Real.exp (-(2 * c) * t) * (p 0 - a) ^ 2 :=
      le_exp_mul_of_hasDerivWithinAt_Ici hVd
        (fun s hs => by nlinarith [hbound (p s) (hp s hs).1 (hinside s hs)]) ht
    have he : Filter.Tendsto (fun t : ℝ => Real.exp (-(2 * c) * t)) Filter.atTop (𝓝 0) := by
      refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Filter.tendsto_id.const_mul_atTop (show 0 < 2 * c by positivity))).congr fun t => ?_
      simp only [Function.comp_apply, id_eq, neg_mul]
    have hlim : Filter.Tendsto (fun t => (p t - a) ^ 2) Filter.atTop (𝓝 0) :=
      squeeze_zero' (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
        (by filter_upwards [Filter.eventually_ge_atTop 0] with t ht; exact hV t ht)
        (by simpa using he.mul_const ((p 0 - a) ^ 2))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hlim.sqrt

private theorem positive_coefficient (k : ℝ → ℝ) (a : ℝ) (ha : a ∈ angleDomain)
    (hk : ContinuousOn k angleDomain) (hka : 0 < k a) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ angleDomain, |x - a| ≤ r → k a / 2 ≤ k x := by
  have he : {x : ℝ | k a / 2 < k x} ∈ 𝓝[angleDomain] a :=
    (hk a ha).tendsto.eventually (lt_mem_nhds (by linarith : k a / 2 < k a))
  obtain ⟨δ, hδ, hclose⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx hxa
  apply le_of_lt
  apply hclose
  refine ⟨?_, hx⟩
  rw [Metric.mem_ball, Real.dist_eq]
  linarith
private theorem stable_of_factor (F k : ℝ → ℝ) (a r : ℝ) (hr : 0 < r)
    (hphys : Icc (a - r) (a + r) ⊆ angleDomain)
    (hk : ContinuousOn k angleDomain) (hka : 0 < k a)
    (hfac : ∀ x ∈ angleDomain, |x - a| ≤ r → F x = -k x * (x - a)) :
    IsAsymptoticallyStable F a := by
  have ha : a ∈ angleDomain := hphys ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ, hkδ⟩ := positive_coefficient k a ha hk hka
  refine stable_of_bound F a (min r δ) (k a / 2) (lt_min hr hδ) (half_pos hka)
    (fun x hx => hphys ⟨by linarith [hx.1, min_le_left r δ],
      by linarith [hx.2, min_le_left r δ]⟩) ?_
  intro x hx hxa
  rw [hfac x hx (hxa.trans (min_le_left _ _))]
  have h := hkδ x hx (hxa.trans (min_le_right _ _))
  nlinarith [sq_nonneg (x - a)]
private theorem unstable_of_bound (F : ℝ → ℝ) (a r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hexists : ∀ b ∈ angleDomain, ∃ p : ℝ → ℝ, IsAngleSolution F p ∧ p 0 = b)
    (hnear : ∀ δ : ℝ, 0 < δ → ∃ b ∈ angleDomain, 0 < |b - a| ∧ |b - a| < δ)
    (hbound : ∀ x ∈ angleDomain, |x - a| ≤ r → c * (x - a) ^ 2 ≤ (x - a) * F x) :
    ¬ IsLyapunovStable (IsAngleSolution F) a angleDomain := by
  intro hs
  obtain ⟨δ, hδ, hstay⟩ := hs (r / 2) (half_pos hr)
  obtain ⟨b, hb, hba, hbδ⟩ := hnear δ hδ
  obtain ⟨p, hp, hp0⟩ := hexists b hb
  have hclose (t : ℝ) (ht : 0 ≤ t) : |p t - a| < r / 2 :=
    hstay p hp (by simpa [hp0] using hb) (by simpa [hp0] using hbδ) t ht
  have hV0 : 0 < (p 0 - a) ^ 2 := by
    rw [← sq_abs]
    exact sq_pos_of_pos (by simpa only [hp0] using hba)
  have hVd (t : ℝ) (ht : 0 ≤ t) : HasDerivWithinAt (fun t => -((p t - a) ^ 2))
      (-(2 * (p t - a) * F (p t))) (Ici 0) t := by
    simpa using (((hp t ht).2.sub_const a).fun_pow 2).fun_neg
  have hgrowth (t : ℝ) (ht : 0 ≤ t) : Real.exp (2 * c * t) * (p 0 - a) ^ 2 ≤
      (p t - a) ^ 2 := by
    have h := le_exp_mul_of_hasDerivWithinAt_Ici (a := -(2 * c)) hVd
      (fun s hs => by
        have hb := hbound (p s) (hp s hs).1 (by linarith [hclose s hs])
        nlinarith) ht
    simp only [neg_neg, mul_neg] at h
    linarith
  let t := (r ^ 2 + 1) / (2 * c * (p 0 - a) ^ 2)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hid : 2 * c * t * (p 0 - a) ^ 2 = r ^ 2 + 1 := by
    have hp0ne : p 0 - a ≠ 0 := by
      intro he
      rw [he] at hV0
      norm_num at hV0
    dsimp [t]
    field_simp [hp0ne]
  have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * c * t)) hV0.le
  have hcloset := hclose t ht
  have habs : |p t - a| ^ 2 = (p t - a) ^ 2 := sq_abs _
  have hsquare := mul_pos (sub_pos.mpr hcloset)
    (show 0 < r / 2 + |p t - a| by linarith [abs_nonneg (p t - a)])
  nlinarith only [hexp, hid, hgrowth t ht, hsquare, habs, hV0]
private theorem unstable_of_factor (F k : ℝ → ℝ) (a r : ℝ) (hr : 0 < r)
    (ha : a ∈ angleDomain) (hk : ContinuousOn k angleDomain) (hka : 0 < k a)
    (hexists : ∀ b ∈ angleDomain, ∃ p : ℝ → ℝ, IsAngleSolution F p ∧ p 0 = b)
    (hnear : ∀ δ : ℝ, 0 < δ → ∃ b ∈ angleDomain, 0 < |b - a| ∧ |b - a| < δ)
    (hfac : ∀ x ∈ angleDomain, |x - a| ≤ r → F x = k x * (x - a)) :
    ¬ IsLyapunovStable (IsAngleSolution F) a angleDomain := by
  obtain ⟨δ, hδ, hkδ⟩ := positive_coefficient k a ha hk hka
  refine unstable_of_bound F a (min r δ) (k a / 2) (lt_min hr hδ) (half_pos hka)
    hexists hnear ?_
  intro x hx hxa
  rw [hfac x hx (hxa.trans (min_le_left _ _))]
  have h := hkδ x hx (hxa.trans (min_le_right _ _))
  nlinarith [sq_nonneg (x - a)]

private theorem time_change (h : ℝ → ℝ) (hh : Continuous h) (hp : ∀ x, 0 < h x)
    (M : ℝ) (hM : 0 < M) (hbound : ∀ x, h x ≤ M) :
    ∃ α : ℝ → ℝ, α 0 = 0 ∧ (∀ t, HasDerivAt α (h (α t)) t) ∧
      ∀ t, 0 ≤ t → 0 ≤ α t := by
  let f : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, 1 / h s
  have hi : Continuous (fun x => 1 / h x) := continuous_const.div hh (fun x => (hp x).ne')
  have hf (x : ℝ) : HasDerivAt f (1 / h x) x :=
    intervalIntegral.integral_hasDerivAt_right (hi.intervalIntegrable 0 x)
      (hi.stronglyMeasurableAtFilter _ _) hi.continuousAt
  have hf0 : f 0 = 0 := by simp [f]
  have hdiff : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hgrow {x y : ℝ} (hxy : x ≤ y) : (1 / M) * (y - x) ≤ f y - f x :=
    mul_sub_le_image_sub_of_le_deriv hdiff (fun x => by
      rw [(hf x).deriv]
      exact (div_le_div_iff₀ hM (hp x)).mpr (by simpa using hbound x)) hxy
  have hmono : StrictMono f := strictMono_of_hasDerivAt_pos hf (fun x => one_div_pos.mpr (hp x))
  have hsurj : Function.Surjective f := by
    intro y
    let R := (|y| + 1) * M
    have hR : 0 < R := by dsimp [R]; positivity
    have hright := hgrow (show (0 : ℝ) ≤ R from hR.le)
    have hleft := hgrow (show -R ≤ (0 : ℝ) by linarith)
    have hcancel : (1 / M) * R = |y| + 1 := by dsimp [R]; field_simp
    have hrange : y ∈ Icc (f (-R)) (f R) := by
      rw [hf0, sub_zero] at hright
      rw [hf0] at hleft
      constructor <;> nlinarith [le_abs_self y, neg_le_abs y]
    obtain ⟨x, -, hfx⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
      hdiff.continuous.continuousOn hrange
    exact ⟨x, hfx⟩
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective f hsurj
  have he (x : ℝ) : e x = f x := rfl
  have he0 : e 0 = 0 := hf0
  refine ⟨e.symm, ?_, ?_, ?_⟩
  · exact e.symm_apply_eq.mpr he0.symm
  · intro t
    have hd := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
      (hf (e.symm t)) (one_div_ne_zero (hp (e.symm t)).ne')
      (Filter.Eventually.of_forall (fun y => e.apply_symm_apply y))
    simpa only [one_div, inv_inv] using hd
  · intro t ht
    have := e.symm.monotone ht
    rw [e.symm_apply_eq.mpr he0.symm] at this
    exact this
private theorem scaled_exists (g m : ℝ → ℝ) (K : NNReal)
    (hg : LipschitzOnWith K g angleDomain) (hg0 : 0 < g 0) (hgtop : g (Real.pi / 2) = 0)
    (hm : ContinuousOn m angleDomain) (hmpos : ∀ x ∈ angleDomain, 0 < m x)
    (a : ℝ) (ha : a ∈ angleDomain) :
    ∃ p : ℝ → ℝ, IsAngleSolution (fun x => m x * g x) p ∧ p 0 = a := by
  let C : ℝ → ℝ := fun x => max 0 (min (Real.pi / 2) x)
  have hClip : LipschitzWith 1 C := (LipschitzWith.id.const_min _).const_max _
  have hCmem (x : ℝ) : C x ∈ angleDomain := by
    refine ⟨le_max_left _ _, max_le (half_pos Real.pi_pos).le (min_le_left _ _)⟩
  have hCeq (x : ℝ) (hx : x ∈ angleDomain) : C x = x := by
    dsimp [C]
    rw [min_eq_right hx.2, max_eq_right hx.1]
  let G : ℝ → ℝ := fun x => g (C x)
  have hGlip : LipschitzWith K G := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc dist (G x) (G y) ≤ K * dist (C x) (C y) := hg.dist_le_mul _ (hCmem x) _ (hCmem y)
      _ ≤ K * dist x y := by
        simpa using mul_le_mul_of_nonneg_left (hClip.dist_le_mul x y) K.coe_nonneg
  obtain ⟨q, ⟨hq0, hqd⟩, -⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (fun _ x => G x) 0 a K (hGlip.continuous.comp continuous_snd) (fun _ => hGlip)
  have hqc : Continuous q := continuous_iff_continuousAt.mpr (fun t => (hqd t).continuousAt)
  have hqphys (t : ℝ) (ht : 0 ≤ t) : q t ∈ angleDomain := by
    constructor
    · have h := image_le_of_deriv_right_lt_deriv_boundary' hqc.neg.continuousOn
        (fun s (_hs : s ∈ Ico 0 t) => (hqd s).neg.hasDerivWithinAt)
        (B := fun _ => 0) (B' := fun _ => 0) (by change -q 0 ≤ 0; rw [hq0]; linarith [ha.1])
        continuousOn_const (fun s _ => hasDerivWithinAt_const s _ _)
        (fun s _ hs => by
          change -q s = 0 at hs
          have he : q s = 0 := by linarith
          have hC0 : C 0 = 0 := hCeq 0 ⟨le_rfl, (half_pos Real.pi_pos).le⟩
          simpa only [G, he, hC0] using neg_neg_of_pos hg0) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
      change -q t ≤ 0 at h
      linarith
    · apply le_of_forall_pos_le_add
      intro ε hε
      let δ := ε / (t + 1)
      have hδ : 0 < δ := div_pos hε (by linarith)
      have h := image_le_of_deriv_right_lt_deriv_boundary' hqc.continuousOn
        (fun s (_hs : s ∈ Ico 0 t) => (hqd s).hasDerivWithinAt)
        (B := fun s => Real.pi / 2 + δ * (s + 1)) (B' := fun _ => δ)
        (by rw [hq0]; simp only [zero_add, mul_one]; linarith [ha.2]) (by fun_prop)
        (fun s _ => by simpa using ((((hasDerivAt_id s).add_const 1).const_mul δ).const_add
          (Real.pi / 2)).hasDerivWithinAt)
        (fun s hs he => by
          have hqtop : Real.pi / 2 ≤ q s := by rw [he]; nlinarith [hs.1]
          have hCtop : C (q s) = Real.pi / 2 := by
            dsimp [C]
            rw [min_eq_left hqtop, max_eq_right (half_pos Real.pi_pos).le]
          simpa only [G, hCtop, hgtop] using hδ) (show t ∈ Icc 0 t from ⟨ht, le_rfl⟩)
      have he : δ * (t + 1) = ε := by dsimp [δ]; field_simp
      simpa only [he] using h
  let h : ℝ → ℝ := fun s => m (q (max s 0))
  have hh : Continuous h := by
    exact hm.comp_continuous (hqc.comp (continuous_id.max continuous_const))
      (fun s => hqphys (max s 0) (le_max_right _ _))
  have hpos (s : ℝ) : 0 < h s := hmpos _ (hqphys (max s 0) (le_max_right _ _))
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image hm
  let M := max B 0 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hbound (s : ℝ) : h s ≤ M := by
    have h := hB (Set.mem_image_of_mem m (hqphys (max s 0) (le_max_right _ _)))
    dsimp [M]
    linarith [le_max_left B 0]
  obtain ⟨α, hα0, hαd, hαpos⟩ := time_change h hh hpos M hM hbound
  refine ⟨fun t => q (α t), ?_, by simp only [hα0, hq0]⟩
  intro t ht
  have hqα := hqphys (α t) (hαpos t ht)
  refine ⟨hqα, ?_⟩
  have hd := (hqd (α t)).comp t (hαd t)
  have hαmax : max (α t) 0 = α t := max_eq_left (hαpos t ht)
  have hd' := hd.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun s => (rfl : q (α s) = (q ∘ α) s)))
  simpa only [G, hCeq _ hqα, h, hαmax, mul_comm] using hd'.hasDerivWithinAt
private theorem angle_exists (T K φ₀ φBar fStress fMem : ℝ) (m : ℝ → ℝ)
    (hK : 0 < K) (hφBar : φBar < Real.pi)
    (hm : ContinuousOn m angleDomain) (hmpos : ∀ x ∈ angleDomain, 0 < m x)
    (b c : ℝ) (hcb : c < b) (hc0 : 0 < c)
    (hfac : ∀ x : ℝ, x ≤ (Real.pi - φBar) / 2 →
      (fStress - fMem) / 4 + twistingTorque T K φ₀ φBar x = 4 * K * (x - c) * (x - b)) :
    ∀ a ∈ angleDomain, ∃ p : ℝ → ℝ,
      IsAngleSolution (angleField m T K φ₀ φBar fStress fMem) p ∧ p 0 = a := by
  let g : ℝ → ℝ := fun x => Real.cos x *
    ((fStress - fMem) / 4 + twistingTorque T K φ₀ φBar x)
  have hmul : LocallyLipschitz (fun x : ℝ × ℝ => x.1 * x.2) :=
    (show ContDiff ℝ 1 (fun x : ℝ × ℝ => x.1 * x.2) by fun_prop).locallyLipschitz
  have hlink : LocallyLipschitz (fun x : ℝ => T * (Real.pi - 2 * x - φ₀)) :=
    (show ContDiff ℝ 1 (fun x : ℝ => T * (Real.pi - 2 * x - φ₀)) by fun_prop).locallyLipschitz
  have hscale : LocallyLipschitz (fun x : ℝ => 2 * x * K) :=
    (show ContDiff ℝ 1 (fun x : ℝ => 2 * x * K) by fun_prop).locallyLipschitz
  have hactivation : LocallyLipschitz (fun x : ℝ => max (Real.pi - 2 * x - φBar) 0) :=
    ((show ContDiff ℝ 1 (fun x : ℝ => Real.pi - 2 * x - φBar) by
      fun_prop).locallyLipschitz).max_const 0
  have hmyosin : LocallyLipschitz (fun x : ℝ => 2 * x * K * max (Real.pi - 2 * x - φBar) 0) := by
    simpa only [Function.comp_def] using hmul.comp (hscale.prodMk hactivation)
  have hglocal : LocallyLipschitz g := by
    simpa only [g, twistingTorque, Function.comp_def] using hmul.comp
      (Real.contDiff_cos.locallyLipschitz.prodMk
        ((LocallyLipschitz.const ((fStress - fMem) / 4)).add (hlink.sub hmyosin)))
  obtain ⟨Kg, hg⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact angleDomain from isCompact_Icc) hglocal.locallyLipschitzOn
  have hg0 : 0 < g 0 := by
    dsimp [g]
    rw [Real.cos_zero, one_mul, hfac 0 (by linarith)]
    have he : 4 * K * (0 - c) * (0 - b) = 4 * K * c * b := by ring
    rw [he]
    exact mul_pos (mul_pos (mul_pos (by norm_num) hK) hc0) (hc0.trans hcb)
  have hgtop : g (Real.pi / 2) = 0 := by simp [g]
  have hfield : angleField m T K φ₀ φBar fStress fMem = fun x => m x * g x := by
    funext x
    dsimp [angleField, g]
    ring
  rw [hfield]
  exact scaled_exists g m Kg hg hg0 hgtop hm hmpos
private theorem equilibrium_dynamics (T K φ₀ φBar fStress fMem : ℝ)
    (m : ℝ → ℝ) (hT : 0 < T) (hK : 0 < K) (hφ₀ : 0 < φ₀)
    (hφ₀Bar : φ₀ < φBar) (hφBar : φBar < Real.pi)
    (hm : ContinuousOn m angleDomain) (hmpos : ∀ x ∈ angleDomain, 0 < m x)
    (a b c : ℝ) (haeq : a = (Real.pi - φ₀) / 2 + (fStress - fMem) / (8 * T))
    (hatop : a < Real.pi / 2) (haBar : (Real.pi - φBar) / 2 < a)
    (hbBar : b < (Real.pi - φBar) / 2) (hcb : c < b) (hc0 : 0 < c)
    (hfac : ∀ x : ℝ, x ≤ (Real.pi - φBar) / 2 →
      (fStress - fMem) / 4 + twistingTorque T K φ₀ φBar x = 4 * K * (x - c) * (x - b))
    (hexists : ∀ x ∈ angleDomain, ∃ p : ℝ → ℝ,
      IsAngleSolution (angleField m T K φ₀ φBar fStress fMem) p ∧ p 0 = x) :
    let F := angleField m T K φ₀ φBar fStress fMem
    IsAsymptoticallyStable F a ∧ IsAsymptoticallyStable F c ∧
      ¬ IsLyapunovStable (IsAngleSolution F) (Real.pi / 2) angleDomain ∧
      ¬ IsLyapunovStable (IsAngleSolution F) b angleDomain := by
  let F := angleField m T K φ₀ φBar fStress fMem
  have hφBar0 : 0 < φBar := hφ₀.trans hφ₀Bar
  have hB0 : 0 < (Real.pi - φBar) / 2 := half_pos (sub_pos.mpr hφBar)
  have hBtop : (Real.pi - φBar) / 2 < Real.pi / 2 := by linarith
  have ha : a ∈ angleDomain := ⟨by linarith, hatop.le⟩
  have hb : b ∈ angleDomain := ⟨hc0.le.trans hcb.le, (hbBar.trans hBtop).le⟩
  have hc : c ∈ angleDomain := ⟨hc0.le, (hcb.trans (hbBar.trans hBtop)).le⟩
  have hcos (x : ℝ) (hx0 : 0 ≤ x) (hxtop : x < Real.pi / 2) : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by have := Real.pi_pos; linarith, hxtop⟩
  have hroot : (fStress - fMem) / 4 + T * (Real.pi - 2 * a - φ₀) = 0 := by
    rw [haeq]
    field_simp
    ring
  have hupper (x : ℝ) (hx : (Real.pi - φBar) / 2 ≤ x) :
      (fStress - fMem) / 4 + twistingTorque T K φ₀ φBar x = -2 * T * (x - a) := by
    rw [torque_above T K φ₀ φBar x hx]
    nlinarith only [hroot]
  have hsa : IsAsymptoticallyStable F a := by
    let r := min (a - (Real.pi - φBar) / 2) (Real.pi / 2 - a) / 2
    have hr : 0 < r := half_pos (lt_min (sub_pos.mpr haBar) (sub_pos.mpr hatop))
    have hrB : r ≤ (a - (Real.pi - φBar) / 2) / 2 := by
      dsimp [r]; linarith [min_le_left (a - (Real.pi - φBar) / 2) (Real.pi / 2 - a)]
    have hrtop : r ≤ (Real.pi / 2 - a) / 2 := by
      dsimp [r]; linarith [min_le_right (a - (Real.pi - φBar) / 2) (Real.pi / 2 - a)]
    apply stable_of_factor F (fun x => 2 * T * m x * Real.cos x) a r hr
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by fun_prop)
      (by have := hmpos a ha; have := hcos a ha.1 hatop; positivity)
    intro x _ hx
    dsimp [F, angleField]
    rw [hupper x (by linarith [(abs_le.mp hx).1])]
    ring
  have hsc : IsAsymptoticallyStable F c := by
    let r := min c (min ((Real.pi - φBar) / 2 - c) (b - c)) / 2
    have hr : 0 < r := half_pos (lt_min hc0
      (lt_min (sub_pos.mpr (hcb.trans hbBar)) (sub_pos.mpr hcb)))
    have hr0 : r ≤ c / 2 := by
      dsimp [r]
      linarith [min_le_left c (min ((Real.pi - φBar) / 2 - c) (b - c))]
    have hrB : r ≤ ((Real.pi - φBar) / 2 - c) / 2 := by
      dsimp [r]; linarith [(min_le_right c (min ((Real.pi - φBar) / 2 - c) (b - c))).trans
        (min_le_left ((Real.pi - φBar) / 2 - c) (b - c))]
    apply stable_of_factor F (fun x => 4 * K * m x * Real.cos x * (b - x)) c r hr
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by fun_prop)
      (by have := hmpos c hc; have := hcos c hc.1 (hcb.trans (hbBar.trans hBtop));
          have := sub_pos.mpr hcb; positivity)
    intro x _ hx
    dsimp [F, angleField]
    rw [hfac x (by linarith [(abs_le.mp hx).2])]
    ring
  have hu : ¬ IsLyapunovStable (IsAngleSolution F) (Real.pi / 2) angleDomain := by
    let r := (Real.pi / 2 - a) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hatop)
    apply unstable_of_factor F
      (fun x => 2 * T * m x * (x - a) * Real.sinc (Real.pi / 2 - x))
      (Real.pi / 2) r hr ⟨(half_pos Real.pi_pos).le, le_rfl⟩ (by fun_prop)
      (by have := hmpos (Real.pi / 2) ⟨(half_pos Real.pi_pos).le, le_rfl⟩;
          simp only [sub_self, Real.sinc_zero, mul_one]; positivity) hexists
    · intro δ hδ
      let η := min δ (Real.pi / 2) / 2
      have hη : 0 < η := half_pos (lt_min hδ (half_pos Real.pi_pos))
      have hηδ : η < δ := by dsimp [η]; linarith [min_le_left δ (Real.pi / 2)]
      have hηtop : η ≤ Real.pi / 2 := by
        dsimp [η]; have := Real.pi_pos; linarith [min_le_right δ (Real.pi / 2)]
      refine ⟨Real.pi / 2 - η, ⟨by linarith, by linarith⟩, ?_, ?_⟩ <;>
        simpa only [sub_sub_cancel_left, abs_neg, abs_of_pos hη]
    · intro x _ hx
      have hcosx : Real.cos x = (Real.pi / 2 - x) * Real.sinc (Real.pi / 2 - x) := by
        rw [← Real.sin_pi_div_two_sub]
        by_cases hz : Real.pi / 2 - x = 0
        · simp [hz]
        · rw [Real.sinc_of_ne_zero hz]
          exact (mul_div_cancel₀ _ hz).symm
      dsimp [F, angleField]
      rw [hupper x (by dsimp [r] at hx; linarith [(abs_le.mp hx).1]), hcosx]
      ring
  have hub : ¬ IsLyapunovStable (IsAngleSolution F) b angleDomain := by
    let r := ((Real.pi - φBar) / 2 - b) / 2
    have hr : 0 < r := half_pos (sub_pos.mpr hbBar)
    apply unstable_of_factor F (fun x => 4 * K * m x * Real.cos x * (x - c))
      b r hr hb (by fun_prop)
      (by have := hmpos b hb; have := hcos b hb.1 (hbBar.trans hBtop);
          have := sub_pos.mpr hcb; positivity) hexists
    · intro δ hδ
      let η := min δ (Real.pi / 2 - b) / 2
      have hη : 0 < η := half_pos (lt_min hδ (sub_pos.mpr (hbBar.trans hBtop)))
      have hηδ : η < δ := by dsimp [η]; linarith [min_le_left δ (Real.pi / 2 - b)]
      have hηtop : η ≤ Real.pi / 2 - b := by
        dsimp [η]; linarith [min_le_right δ (Real.pi / 2 - b)]
      refine ⟨b + η, ⟨by linarith [hb.1], by linarith⟩, ?_, ?_⟩ <;>
        simpa only [add_sub_cancel_left, abs_of_pos hη]
    · intro x _ hx
      dsimp [F, angleField]
      rw [hfac x (by dsimp [r] at hx; linarith [(abs_le.mp hx).2])]
      ring
  exact ⟨hsa, hsc, hu, hub⟩

/-- **Filament-angle bistability, Lemma 1 and Theorem 2 of Hirsch–Manhart–Schmeiser.**
Under the twisting-stiffness condition of their Lemma 1, the unperturbed torque has exactly
three simple zeros in `(0, π/2)`: the cross-link zero `(π - φ₀)/2` above the myosin activation
threshold `(π - φBar)/2`, and two myosin-branch zeros below it, each with nonzero derivative.
For a sufficiently small force imbalance, the angle equation then has exactly four stationary
angles in `[0, π/2]`, with the displayed cross-link equilibrium above the myosin activation
threshold and two equilibria below it. The cross-link equilibrium and the smaller myosin
equilibrium are locally asymptotically stable; the other two are Lyapunov unstable relative
to the physical interval, including its upper endpoint. At either stable angle, every edge
trajectory is affine with the stated constant velocity.

The assumption `φ₀ > 0` strengthens the source's angle assumptions to make the upper ordering
strict. The suppressed autonomous multiplier is modeled as continuous and strictly positive on
the physical interval; `μA > 0` and `L > 0` express the physical drag and length nondegeneracy.
Forward angular solutions exist from every physical initial angle, so the stability claims do
not depend on an empty solution relation.

Source: S. Hirsch, A. Manhart and C. Schmeiser, "Mathematical modeling of myosin induced
bistability of lamellipodial fragments", Journal of Mathematical Biology 74 (2017), 1–22,
Lemma 1 and Theorem 2, https://doi.org/10.1007/s00285-016-1008-2. -/
public theorem filament_angle_bistability (μT μTM φ₀ φBar v μA L : ℝ)
    (hμT : 0 < μT) (hφ₀ : 0 < φ₀) (hφ₀Bar : φ₀ < φBar) (hφBar : φBar < Real.pi)
    (hμA : 0 < μA) (hL : 0 < L)
    (hmyosin : μTM / μT >
      (φBar + Real.pi - 2 * φ₀ +
        2 * Real.sqrt ((Real.pi - φ₀) * (φBar - φ₀))) / (Real.pi - φBar) ^ 2)
    (m : ℝ → ℝ) (hm : ContinuousOn m angleDomain)
    (hmpos : ∀ ω ∈ angleDomain, 0 < m ω) :
    (∃ ω₁₀ ω₂₀ ω₃₀ : ℝ,
      ω₁₀ = (Real.pi - φ₀) / 2 ∧
      ω₁₀ < Real.pi / 2 ∧ (Real.pi - φBar) / 2 < ω₁₀ ∧
      ω₂₀ < (Real.pi - φBar) / 2 ∧ ω₃₀ < ω₂₀ ∧ 0 < ω₃₀ ∧
      (∀ ω ∈ Set.Ioo 0 (Real.pi / 2), twistingTorque μT μTM φ₀ φBar ω = 0 ↔
        ω = ω₁₀ ∨ ω = ω₂₀ ∨ ω = ω₃₀) ∧
      (∃ d₁₀ : ℝ, d₁₀ ≠ 0 ∧ HasDerivAt (twistingTorque μT μTM φ₀ φBar) d₁₀ ω₁₀) ∧
      (∃ d₂₀ : ℝ, d₂₀ ≠ 0 ∧ HasDerivAt (twistingTorque μT μTM φ₀ φBar) d₂₀ ω₂₀) ∧
      (∃ d₃₀ : ℝ, d₃₀ ≠ 0 ∧ HasDerivAt (twistingTorque μT μTM φ₀ φBar) d₃₀ ω₃₀)) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ fStress fMem : ℝ, |fStress - fMem| < ε →
      let F := angleField m μT μTM φ₀ φBar fStress fMem
      ∃ ω₁ ω₂ ω₃ : ℝ,
        ω₁ = (Real.pi - φ₀) / 2 + (fStress - fMem) / (8 * μT) ∧
        ω₁ < Real.pi / 2 ∧ (Real.pi - φBar) / 2 < ω₁ ∧
        ω₂ < (Real.pi - φBar) / 2 ∧ ω₃ < ω₂ ∧ 0 < ω₃ ∧
        (∀ ω ∈ angleDomain, F ω = 0 ↔
          ω = Real.pi / 2 ∨ ω = ω₁ ∨ ω = ω₂ ∨ ω = ω₃) ∧
        (∀ a ∈ angleDomain, ∃ p : ℝ → ℝ, IsAngleSolution F p ∧ p 0 = a) ∧
        IsAsymptoticallyStable F ω₁ ∧ IsAsymptoticallyStable F ω₃ ∧
        ¬ IsLyapunovStable (IsAngleSolution F) (Real.pi / 2) angleDomain ∧
        ¬ IsLyapunovStable (IsAngleSolution F) ω₂ angleDomain ∧
        (∀ a : ℝ, a = ω₁ ∨ a = ω₃ →
          (∀ y₀ : ℝ, IsEdgeSolution v μA L fStress fMem (fun _ => a)
            (fun t => y₀ + edgeVelocity v μA L fStress fMem a * t)) ∧
          (∀ y : ℝ → ℝ, IsEdgeSolution v μA L fStress fMem (fun _ => a) y →
            ∀ t : ℝ, 0 ≤ t → y t = y 0 + edgeVelocity v μA L fStress fMem a * t))
    := by
  constructor
  · exact unperturbed μT μTM φ₀ φBar hμT hφ₀ hφ₀Bar hφBar hmyosin
  · obtain ⟨hK, ε, hε, hroots⟩ := perturbed_roots μT μTM φ₀ φBar hμT hφ₀ hφ₀Bar hφBar
      hmyosin m hmpos
    refine ⟨ε, hε, ?_⟩
    intro fStress fMem hf
    obtain ⟨a, b, c, haeq, hatop, haBar, hbBar, hcb, hc0, hzeros, hfac⟩ :=
      hroots fStress fMem hf
    have hexists : ∀ x ∈ angleDomain, ∃ p : ℝ → ℝ,
        IsAngleSolution (angleField m μT μTM φ₀ φBar fStress fMem) p ∧ p 0 = x := by
      exact angle_exists μT μTM φ₀ φBar fStress fMem m hK hφBar hm hmpos b c hcb hc0 hfac
    obtain ⟨hsa, hsc, hu, hub⟩ := equilibrium_dynamics μT μTM φ₀ φBar fStress fMem m
      hμT hK hφ₀ hφ₀Bar hφBar hm hmpos a b c haeq hatop haBar hbBar hcb hc0 hfac hexists
    exact ⟨a, b, c, haeq, hatop, haBar, hbBar, hcb, hc0, hzeros, hexists, hsa, hsc,
      hu, hub, fun x _ => edge_motion v μA L fStress fMem x hμA hL⟩

end WantedExt.Biology.FilamentAngleBistabilityWanted
