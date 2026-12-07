/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The behavioral-feedback SIR model: definitions and the invariant of motion

The behavioral-feedback SIR model of M. Alutto, L. Cianfanelli, G. Como, F. Fagnani and
F. Parise, *Behavioral-feedback SIR epidemic model: analysis and control*, 2025 IEEE 64th
Conference on Decision and Control (CDC), 3615–3621, Section 2, evolves the susceptible,
infected and recovered fractions `(x, y, z)` by
`x' = -(b(x) / (1 + a y)) x y`, `y' = (b(x) / (1 + a y)) x y - γ y`, `z' = γ y`,
with recovery rate `γ > 0`, prevalence sensitivity `a ≥ 0` and a transmission rate
`b : [0, 1] → (0, ∞)` that is differentiable and non-decreasing.

## Conventions

The rate `b` is a function `ℝ → ℝ` whose hypotheses are stated on `[0, 1]` only: positivity
(`∀ x ∈ Icc 0 1, 0 < b x`), differentiability (`DifferentiableOn ℝ b (Icc 0 1)`) and
monotonicity (`MonotoneOn b (Icc 0 1)`). Since the model only gives `b` on `[0, 1]`, a solution
(`IsSolution`) is a curve whose susceptible fraction stays in `[0, 1]`, the domain of `b`, and
which satisfies the three equations at every `t ≥ 0`, with derivatives within `[0, ∞)` (so a
right derivative at `t = 0`). Divisions follow Lean's convention `x / 0 = 0`; every statement
that needs a denominator to be nonzero assumes it.

## Main definitions

* `reproductionNumber`: `R(x, y) = x b(x) / (γ (1 + a y))`.
* `rho`: `ρ(x, y) = 1 - 1 / R(x, y)`.
* `integratingExponent`: `g(x) = ∫₁ˣ γ a / (s b(s)) ds`.
* `invariant`: `ψ(x, y) = y e^{-g(x)} - ∫₁ˣ e^{-g(s)} (-1 + γ / (s b(s))) ds`.
* `IsSolution`: the three equations on `[0, ∞)`.

## Main results

* `hasFDerivAt_invariant`: `ψ` is differentiable at every `(x, y)` with `0 < x < 1`, with
  `ψ_x = e^{-g(x)} ρ(x, y)` and `ψ_y = e^{-g(x)}`.
* `IsSolution.infected_nonneg`, `IsSolution.infected_pos`, `IsSolution.infected_eq_zero`,
  `IsSolution.susceptible_pos`, `IsSolution.antitoneOn_susceptible`,
  `IsSolution.tendsto_infectionFree`: basic dynamics of a solution with `y(0) ≥ 0`.
* `IsSolution.invariant_eq`: `ψ` is constant along every solution with `y(0) ≥ 0`, `x(0) > 0`
  and `x(0) + y(0) ≤ 1`.
-/

@[expose] public section

open Set Filter Real
open scoped Topology

namespace Domains.Biology.Epidemiology.BehavioralFeedbackSIR

/-- **Reproduction number of the behavioral-feedback SIR model.** For a transmission rate
`b : ℝ → ℝ`, a prevalence sensitivity `a` and a recovery rate `γ`, the reproduction number at
the susceptible and infected fractions `(x, y)` is `R(x, y) = x b(x) / (γ (1 + a y))`, with
`x / 0 = 0`. -/
noncomputable def reproductionNumber (b : ℝ → ℝ) (a γ x y : ℝ) : ℝ :=
  x * b x / (γ * (1 + a * y))

/-- **Companion of the reproduction number of the behavioral-feedback SIR model.**
`ρ(x, y) = 1 - 1 / R(x, y)`, where `R = reproductionNumber b a γ` and `1 / 0 = 0`. -/
noncomputable def rho (b : ℝ → ℝ) (a γ x y : ℝ) : ℝ :=
  1 - 1 / reproductionNumber b a γ x y

/-- **Integrating exponent of the invariant of motion of the behavioral-feedback SIR model.**
`g(x) = ∫₁ˣ γ a / (s b(s)) ds`, an interval integral, with `x / 0 = 0` in the integrand and
Lean's value `0` for a non-integrable integrand. -/
noncomputable def integratingExponent (b : ℝ → ℝ) (a γ x : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..x, γ * a / (s * b s)

/-- **Invariant of motion of the behavioral-feedback SIR model.** With
`g = integratingExponent b a γ`,
`ψ(x, y) = y e^{-g(x)} - ∫₁ˣ e^{-g(s)} (-1 + γ / (s b(s))) ds`, an interval integral, with
`x / 0 = 0` in the integrand and Lean's value `0` for a non-integrable integrand. -/
noncomputable def invariant (b : ℝ → ℝ) (a γ x y : ℝ) : ℝ :=
  y * exp (-integratingExponent b a γ x) -
    ∫ s in (1 : ℝ)..x, exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s))

/-- **Solution of the behavioral-feedback SIR model for `t ≥ 0`.** The curves `x`, `y`, `z`
(susceptible, infected and recovered fractions) solve
`x' = -(b(x) / (1 + a y)) x y`, `y' = (b(x) / (1 + a y)) x y - γ y`, `z' = γ y` at every
`t ≥ 0`, with derivatives within `[0, ∞)` (a right derivative at `t = 0`), and `x t` lies in
`[0, 1]`, the domain of the transmission rate `b`, for every `t ≥ 0`. -/
def IsSolution (b : ℝ → ℝ) (a γ : ℝ) (x y z : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → x t ∈ Icc (0 : ℝ) 1 ∧
    HasDerivWithinAt x (-(b (x t) / (1 + a * y t) * x t * y t)) (Ici 0) t ∧
    HasDerivWithinAt y (b (x t) / (1 + a * y t) * x t * y t - γ * y t) (Ici 0) t ∧
    HasDerivWithinAt z (γ * y t) (Ici 0) t

variable {b : ℝ → ℝ} {a γ : ℝ}

-- For `γ ≠ 0`, the right-hand side `(b(x) / (1 + a y)) x y - γ y` of the infected equation
-- equals `(R(x, y) - 1) γ y`.
theorem infected_rhs_eq (hγ : γ ≠ 0) (x y : ℝ) :
    b x / (1 + a * y) * x * y - γ * y = (reproductionNumber b a γ x y - 1) * γ * y := by
  rcases eq_or_ne (1 + a * y) 0 with h0 | h0
  · simp [reproductionNumber, h0]
  · simp only [reproductionNumber]
    field_simp

-- When `R(x, y) > 0`, `ρ(x, y) ≥ 0` if and only if `R(x, y) ≥ 1`.
theorem rho_nonneg_iff {x y : ℝ} (hR : 0 < reproductionNumber b a γ x y) :
    0 ≤ rho b a γ x y ↔ 1 ≤ reproductionNumber b a γ x y := by
  rw [rho, sub_nonneg, div_le_one hR]

/-! ### Linear equations along a curve -/

-- A curve continuous on `[t₀, T]` with right derivative `u' = k u` on `[t₀, T)`, `k` continuous
-- on `[t₀, T]`, is `u(t₀) e^{∫ k}` on `[t₀, T]`.
theorem eq_mul_exp_integral_of_right {u k : ℝ → ℝ} {t₀ T : ℝ}
    (hk : ContinuousOn k (Icc t₀ T)) (huc : ContinuousOn u (Icc t₀ T))
    (hu : ∀ t ∈ Ico t₀ T, HasDerivWithinAt u (k t * u t) (Ici t) t) :
    ∀ t ∈ Icc t₀ T, u t = u t₀ * exp (∫ s in t₀..t, k s) := by
  intro t ht
  have hT : t₀ ≤ T := ht.1.trans ht.2
  set k' : ℝ → ℝ := fun s => k (max t₀ (min T s)) with hk'
  have hk'c : Continuous k' := hk.comp_continuous (by fun_prop)
    fun s => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hk'eq : ∀ s ∈ Icc t₀ T, k' s = k s := fun s hs => by
    simp only [hk', min_eq_right hs.2, max_eq_right hs.1]
  set G : ℝ → ℝ := fun t => ∫ s in t₀..t, k' s with hG
  have hGd : ∀ s, HasDerivAt G (k' s) s := fun s =>
    (hk'c.integral_hasStrictDerivAt t₀ s).hasDerivAt
  have hFd : ∀ s ∈ Ico t₀ T,
      HasDerivWithinAt (fun s => u s * exp (-G s)) 0 (Ici s) s := fun s hs => by
    have h1 := (hu s hs).mul ((hGd s).neg.exp.hasDerivWithinAt (s := Ici s))
    convert h1 using 1
    rw [hk'eq s (Ico_subset_Icc_self hs)]
    ring
  have hcont : ContinuousOn (fun s => u s * exp (-G s)) (Icc t₀ T) := fun s hs =>
    (huc s hs).mul ((hGd s).neg.exp.continuousAt.continuousWithinAt)
  have hconst := constant_of_has_deriv_right_zero hcont hFd t ht
  have hG0 : G t₀ = 0 := intervalIntegral.integral_same
  have hGt : G t = ∫ s in t₀..t, k s := intervalIntegral.integral_congr fun s hs => by
    rw [uIcc_of_le ht.1] at hs
    exact hk'eq s ⟨hs.1, hs.2.trans ht.2⟩
  simp only [hG0, neg_zero, exp_zero, mul_one] at hconst
  rw [← hGt, ← hconst, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

/-! ### The transmission rate on `[0, 1]` -/

section Rate

variable (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
include hb_diff

theorem differentiableAt_rate {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : DifferentiableAt ℝ b x :=
  hb_diff.differentiableAt (Icc_mem_nhds hx.1 hx.2)

theorem continuousOn_rate : ContinuousOn b (Icc 0 1) := hb_diff.continuousOn

include hb_pos

theorem continuousOn_div_mul_rate (c : ℝ) :
    ContinuousOn (fun s => c / (s * b s)) (Ioc 0 1) := by
  refine continuousOn_const.div (continuousOn_id.mul
    ((continuousOn_rate hb_diff).mono Ioc_subset_Icc_self)) fun s hs => ?_
  exact (mul_pos hs.1 (hb_pos s (Ioc_subset_Icc_self hs))).ne'

theorem intervalIntegrable_div_mul_rate (c : ℝ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => c / (s * b s)) MeasureTheory.volume 1 x := by
  refine ((continuousOn_div_mul_rate hb_pos hb_diff c).mono ?_).intervalIntegrable
  rw [uIcc_of_ge hx.2]
  exact Icc_subset_Ioc_iff hx.2 |>.2 ⟨hx.1, le_rfl⟩

theorem continuousOn_integratingExponent {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) :
    ContinuousOn (integratingExponent b a γ) (Icc x₀ 1) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_div_mul_rate hb_pos hb_diff (γ * a) hx₀) left_mem_uIcc
  rwa [uIcc_of_ge hx₀.2] at h

theorem hasDerivAt_integratingExponent {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (integratingExponent b a γ) (γ * a / (x * b x)) x := by
  have hc := continuousOn_div_mul_rate hb_pos hb_diff (γ * a)
  have hco : ContinuousOn (fun s => γ * a / (s * b s)) (Ioo 0 1) := hc.mono Ioo_subset_Ioc_self
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_div_mul_rate hb_pos hb_diff (γ * a) (Ioo_subset_Ioc_self hx))
    (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (Ioo_mem_nhds hx.1 hx.2))

-- The integrand of the second term of `ψ`.
theorem continuousOn_invariantIntegrand {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc (0 : ℝ) 1) :
    ContinuousOn (fun s => exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)))
      (Icc x₀ 1) := by
  have hsub : Icc x₀ 1 ⊆ Ioc 0 1 := fun s hs => ⟨hx₀.1.trans_le hs.1, hs.2⟩
  exact ((continuousOn_integratingExponent hb_pos hb_diff hx₀).neg.rexp).mul
    (continuousOn_const.add ((continuousOn_div_mul_rate hb_pos hb_diff γ).mono hsub))

theorem continuousOn_invariantIntegrand_Ioo :
    ContinuousOn (fun s => exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)))
      (Ioo 0 1) := fun s hs => by
  have h := continuousOn_invariantIntegrand (a := a) (γ := γ) hb_pos hb_diff (x₀ := s / 2)
    ⟨half_pos hs.1, by linarith [hs.2]⟩
  exact ((h s ⟨by linarith [hs.1], hs.2.le⟩).continuousAt
    (Icc_mem_nhds (by linarith [hs.1]) hs.2)).continuousWithinAt

theorem intervalIntegrable_invariantIntegrand {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    IntervalIntegrable (fun s => exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)))
      MeasureTheory.volume 1 x := by
  refine (continuousOn_invariantIntegrand hb_pos hb_diff hx).intervalIntegrable_of_Icc ?_
    |>.symm
  exact hx.2

theorem hasDerivAt_invariantIntegral {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => ∫ s in (1 : ℝ)..x,
        exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)))
      (exp (-integratingExponent b a γ x) * (-1 + γ / (x * b x))) x := by
  have hco := continuousOn_invariantIntegrand_Ioo (a := a) (γ := γ) hb_pos hb_diff
  exact intervalIntegral.integral_hasDerivAt_right
    (intervalIntegrable_invariantIntegrand hb_pos hb_diff (Ioo_subset_Ioc_self hx))
    (hco.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hco.continuousAt (Ioo_mem_nhds hx.1 hx.2))

omit hb_pos hb_diff in
theorem rho_eq (x y : ℝ) : rho b a γ x y = 1 - γ * (1 + a * y) / (x * b x) := by
  simp [rho, reproductionNumber]

-- The partial derivative `ψ_y = e^{-g(x)}`, for every `x` and `y`.
omit hb_pos hb_diff in
theorem hasDerivAt_invariant_snd (x y : ℝ) :
    HasDerivAt (fun y => invariant b a γ x y) (exp (-integratingExponent b a γ x)) y := by
  have := ((hasDerivAt_id y).mul_const (exp (-integratingExponent b a γ x))).sub_const
    (∫ s in (1 : ℝ)..x, exp (-integratingExponent b a γ s) * (-1 + γ / (s * b s)))
  simpa [invariant] using this

-- The partial derivative `ψ_x = e^{-g(x)} ρ(x, y)`, for `0 < x < 1`.
theorem hasDerivAt_invariant_fst {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasDerivAt (fun x => invariant b a γ x y)
      (exp (-integratingExponent b a γ x) * rho b a γ x y) x := by
  have hg := hasDerivAt_integratingExponent (a := a) (γ := γ) hb_pos hb_diff hx
  have hI := hasDerivAt_invariantIntegral (a := a) (γ := γ) hb_pos hb_diff hx
  have h := ((hg.neg.exp.const_mul y).sub hI).congr_of_eventuallyEq
    (f₁ := fun x => invariant b a γ x y) (Eventually.of_forall fun _ => rfl)
  refine h.congr_deriv ?_
  simp only [rho_eq, Pi.neg_apply]
  ring

-- `ψ` is differentiable at every `(x, y)` with `0 < x < 1`.
theorem hasFDerivAt_invariant {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => invariant b a γ p.1 p.2)
      ((exp (-integratingExponent b a γ x) * rho b a γ x y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        exp (-integratingExponent b a γ x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hg := hasDerivAt_integratingExponent (a := a) (γ := γ) hb_pos hb_diff hx
  have hI := hasDerivAt_invariantIntegral (a := a) (γ := γ) hb_pos hb_diff hx
  have hE := HasDerivAt.comp_hasFDerivAt (x, y) hg.neg.exp
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y)))
  have hI' := HasDerivAt.comp_hasFDerivAt (x, y) hI (hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y)))
  have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).mul hE).sub hI').congr_of_eventuallyEq
    (f₁ := fun p : ℝ × ℝ => invariant b a γ p.1 p.2) (Eventually.of_forall fun _ => rfl)
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p => ?_
  simp [rho_eq]
  ring

end Rate


/-! ### Basic dynamics of a solution -/

namespace IsSolution

variable {x y z : ℝ → ℝ}

theorem continuousOn_susceptible (h : IsSolution b a γ x y z) : ContinuousOn x (Ici 0) :=
  fun t ht => (h t ht).2.1.continuousWithinAt

theorem continuousOn_infected (h : IsSolution b a γ x y z) : ContinuousOn y (Ici 0) :=
  fun t ht => (h t ht).2.2.1.continuousWithinAt

theorem continuousOn_recovered (h : IsSolution b a γ x y z) : ContinuousOn z (Ici 0) :=
  fun t ht => (h t ht).2.2.2.continuousWithinAt

theorem continuousOn_rate_comp (h : IsSolution b a γ x y z) (hb : ContinuousOn b (Icc 0 1)) :
    ContinuousOn (fun s => b (x s)) (Ici 0) :=
  hb.comp h.continuousOn_susceptible fun s hs => (h s hs).1

theorem add_add_eq (h : IsSolution b a γ x y z) {t : ℝ} (ht : 0 ≤ t) :
    x t + y t + z t = x 0 + y 0 + z 0 := by
  have hd : ∀ s ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt (fun s => x s + y s + z s) 0 (Ici s) s := fun s hs => by
    obtain ⟨-, hx, hy, hz⟩ := h s hs.1
    exact (((hx.add hy).add hz).mono (Ici_subset_Ici.2 hs.1)).congr_deriv (by ring)
  have hc : ContinuousOn (fun s => x s + y s + z s) (Icc 0 t) :=
    ((h.continuousOn_susceptible.add h.continuousOn_infected).add
      h.continuousOn_recovered).mono Icc_subset_Ici_self
  exact constant_of_has_deriv_right_zero hc hd t ⟨ht, le_rfl⟩

theorem infected_nonneg (h : IsSolution b a γ x y z) (hb : ContinuousOn b (Icc 0 1))
    (hy0 : 0 ≤ y 0) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) : 0 ≤ y t₁ := by
  by_contra hneg
  push Not at hneg
  set S : Set ℝ := Icc 0 t₁ ∩ y ⁻¹' Ici 0 with hS
  have hSc : IsClosed S :=
    (h.continuousOn_infected.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht₁⟩, hy0⟩
  have hSbdd : BddAbove S := ⟨t₁, fun s hs => hs.1.2⟩
  set s₀ := sSup S with hs₀def
  have hs₀ : s₀ ∈ S := hSc.csSup_mem ⟨0, h0S⟩ hSbdd
  have hs₀t₁ : s₀ < t₁ := lt_of_le_of_ne hs₀.1.2 fun he => not_le.2 hneg (he ▸ hs₀.2)
  have hlt : ∀ s ∈ Ioc s₀ t₁, y s < 0 := fun s hs => by
    by_contra hc
    push Not at hc
    exact not_le.2 hs.1 (le_csSup hSbdd ⟨⟨hs₀.1.1.trans hs.1.le, hs.2⟩, hc⟩)
  have hcont₀ : ContinuousWithinAt y (Ici s₀) s₀ :=
    (h.continuousOn_infected s₀ hs₀.1.1).mono (Ici_subset_Ici.2 hs₀.1.1)
  have hys₀ : y s₀ = 0 := by
    refine le_antisymm ?_ hs₀.2
    have htend : Tendsto y (𝓝[>] s₀) (𝓝 (y s₀)) :=
      hcont₀.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
    have hev : ∀ᶠ s in 𝓝[>] s₀, y s ≤ 0 :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT hs₀t₁) fun s hs => (hlt s hs).le
    exact le_of_tendsto htend hev
  have hev : ∀ᶠ s in 𝓝[≥] s₀, 0 < 1 + a * y s := by
    have htend : Tendsto (fun s => 1 + a * y s) (𝓝[≥] s₀) (𝓝 (1 + a * y s₀)) :=
      tendsto_const_nhds.add (hcont₀.tendsto.const_mul a)
    rw [hys₀, mul_zero, add_zero] at htend
    exact htend.eventually (lt_mem_nhds one_pos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
  set T := min u t₁ with hTdef
  have hs₀T : s₀ < T := lt_min hu hs₀t₁
  have hk : ContinuousOn (fun s => b (x s) / (1 + a * y s) * x s - γ) (Icc s₀ T) := by
    have hsub' : Icc s₀ T ⊆ Ici 0 := fun s hs => hs₀.1.1.trans hs.1
    refine ((((h.continuousOn_rate_comp hb).mono hsub').div
      (continuousOn_const.add (continuousOn_const.mul (h.continuousOn_infected.mono hsub')))
      fun s hs => ?_).mul (h.continuousOn_susceptible.mono hsub')).sub continuousOn_const
    exact (hsub ⟨hs.1, hs.2.trans (min_le_left _ _)⟩).ne'
  have hexp := eq_mul_exp_integral_of_right hk
    (h.continuousOn_infected.mono fun s hs => hs₀.1.1.trans hs.1) (fun s hs =>
    (((h s (hs₀.1.1.trans hs.1)).2.2.1).mono (Ici_subset_Ici.2 (hs₀.1.1.trans hs.1))).congr_deriv
      (by ring)) T ⟨hs₀T.le, le_rfl⟩
  rw [hys₀, zero_mul] at hexp
  exact (hlt T ⟨hs₀T, min_le_right _ _⟩).ne hexp

theorem one_add_mul_infected_pos (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < 1 + a * y t := by
  have := h.infected_nonneg hb hy0 ht
  positivity

theorem infected_eq_mul_exp (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) :
    y t = y 0 * exp (∫ s in (0 : ℝ)..t, (b (x s) / (1 + a * y s) * x s - γ)) := by
  have hk : ContinuousOn (fun s => b (x s) / (1 + a * y s) * x s - γ) (Icc 0 t) := by
    refine ((((h.continuousOn_rate_comp hb).mono Icc_subset_Ici_self).div
      (continuousOn_const.add (continuousOn_const.mul
        (h.continuousOn_infected.mono Icc_subset_Ici_self))) fun s hs => ?_).mul
      (h.continuousOn_susceptible.mono Icc_subset_Ici_self)).sub continuousOn_const
    exact (h.one_add_mul_infected_pos ha hb hy0 hs.1).ne'
  exact eq_mul_exp_integral_of_right hk (h.continuousOn_infected.mono Icc_subset_Ici_self)
    (fun s hs => (((h s hs.1).2.2.1).mono (Ici_subset_Ici.2 hs.1)).congr_deriv (by ring)) t
    ⟨ht, le_rfl⟩

theorem susceptible_eq_mul_exp (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) {t : ℝ} (ht : 0 ≤ t) :
    x t = x 0 * exp (∫ s in (0 : ℝ)..t, -(b (x s) / (1 + a * y s) * y s)) := by
  have hk : ContinuousOn (fun s => -(b (x s) / (1 + a * y s) * y s)) (Icc 0 t) := by
    refine ((((h.continuousOn_rate_comp hb).mono Icc_subset_Ici_self).div
      (continuousOn_const.add (continuousOn_const.mul
        (h.continuousOn_infected.mono Icc_subset_Ici_self))) fun s hs => ?_).mul
      (h.continuousOn_infected.mono Icc_subset_Ici_self)).neg
    exact (h.one_add_mul_infected_pos ha hb hy0 hs.1).ne'
  exact eq_mul_exp_integral_of_right hk (h.continuousOn_susceptible.mono Icc_subset_Ici_self)
    (fun s hs => (((h s hs.1).2.1).mono (Ici_subset_Ici.2 hs.1)).congr_deriv (by ring)) t
    ⟨ht, le_rfl⟩

theorem infected_pos (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 < y 0) {t : ℝ} (ht : 0 ≤ t) : 0 < y t := by
  rw [h.infected_eq_mul_exp ha hb hy0.le ht]
  positivity

theorem infected_eq_zero (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : y 0 = 0) {t : ℝ} (ht : 0 ≤ t) : y t = 0 := by
  rw [h.infected_eq_mul_exp ha hb hy0.ge ht, hy0, zero_mul]

theorem susceptible_pos (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) (hx0 : 0 < x 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < x t := by
  rw [h.susceptible_eq_mul_exp ha hb hy0 ht]
  positivity

theorem susceptible_eq_zero (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) (hx0 : x 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    x t = 0 := by
  rw [h.susceptible_eq_mul_exp ha hb hy0 ht, hx0, zero_mul]

theorem hasDerivAt_of_pos (h : IsSolution b a γ x y z) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (-(b (x t) / (1 + a * y t) * x t * y t)) t ∧
      HasDerivAt y (b (x t) / (1 + a * y t) * x t * y t - γ * y t) t ∧
      HasDerivAt z (γ * y t) t := by
  obtain ⟨-, hx, hy, hz⟩ := h t ht.le
  exact ⟨hx.hasDerivAt (Ici_mem_nhds ht), hy.hasDerivAt (Ici_mem_nhds ht),
    hz.hasDerivAt (Ici_mem_nhds ht)⟩

theorem monotoneOn_recovered (h : IsSolution b a γ x y z) (hγ : 0 ≤ γ)
    (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) : MonotoneOn z (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) h.continuousOn_recovered ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => (h.hasDerivAt_of_pos ht).2.2.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(h.hasDerivAt_of_pos ht).2.2.deriv]
    exact mul_nonneg hγ (h.infected_nonneg hb hy0 ht.le)

theorem antitoneOn_susceptible (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0) :
    AntitoneOn x (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) h.continuousOn_susceptible ?_ ?_
  · rw [interior_Ici]
    exact fun t ht => (h.hasDerivAt_of_pos ht).1.differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro t ht
    rw [(h.hasDerivAt_of_pos ht).1.deriv, neg_nonpos]
    have h1 := hb_pos _ (h t ht.le).1
    have h2 := h.one_add_mul_infected_pos ha hb hy0 ht.le
    have h3 := (h t ht.le).1.1
    have h4 := h.infected_nonneg hb hy0 ht.le
    positivity


theorem invariant_eq (h : IsSolution b a γ x y z) (ha : 0 ≤ a)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb_diff : DifferentiableOn ℝ b (Icc 0 1))
    (hy0 : 0 ≤ y 0) (hx0 : 0 < x 0) (hsum : x 0 + y 0 ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    invariant b a γ (x t) (y t) = invariant b a γ (x 0) (y 0) := by
  have hb := continuousOn_rate hb_diff
  rcases eq_or_lt_of_le hy0 with hy0' | hy0'
  · -- No infection: the state does not move.
    have hy : ∀ s, 0 ≤ s → y s = 0 := fun s hs => h.infected_eq_zero ha hb hy0'.symm hs
    have hx : x t = x 0 := by
      rw [h.susceptible_eq_mul_exp ha hb hy0 ht]
      have : ∫ s in (0 : ℝ)..t, -(b (x s) / (1 + a * y s) * y s) = 0 := by
        refine (intervalIntegral.integral_congr fun s hs => ?_).trans
          intervalIntegral.integral_zero
        rw [uIcc_of_le ht] at hs
        simp [hy s hs.1]
      rw [this, exp_zero, mul_one]
    rw [hx, hy t ht, hy 0 le_rfl]
  · have hx1 : x 0 < 1 := by linarith
    have hmem : ∀ s, 0 ≤ s → x s ∈ Ioo (0 : ℝ) 1 := fun s hs =>
      ⟨h.susceptible_pos ha hb hy0 hx0 hs,
        ((h.antitoneOn_susceptible ha hb_pos hb hy0) (mem_Ici.2 le_rfl) hs hs).trans_lt hx1⟩
    have hd : ∀ s ∈ Ico (0 : ℝ) t,
        HasDerivWithinAt (fun s => invariant b a γ (x s) (y s)) 0 (Ici s) s := fun s hs => by
      obtain ⟨-, hxd, hyd, -⟩ := h s hs.1
      have hF := hasFDerivAt_invariant (a := a) (γ := γ) hb_pos hb_diff (hmem s hs.1) (y s)
      have hc := (hF.comp_hasDerivWithinAt (x := s) (HasDerivWithinAt.prodMk hxd hyd)).mono
        (Ici_subset_Ici.2 hs.1)
      refine hc.congr_deriv ?_
      have hxs := (hmem s hs.1).1
      have hbs := hb_pos _ (Ioo_subset_Icc_self (hmem s hs.1))
      have hys := h.one_add_mul_infected_pos ha hb hy0 hs.1
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, rho_eq]
      field_simp
      ring
    have hc : ContinuousOn (fun s => invariant b a γ (x s) (y s)) (Icc 0 t) := fun s hs =>
      (hasFDerivAt_invariant (a := a) (γ := γ) hb_pos hb_diff (hmem s hs.1)
        (y s)).continuousAt.comp_continuousWithinAt (f := fun s => (x s, y s))
        (((h.continuousOn_susceptible s hs.1).prodMk (h.continuousOn_infected s hs.1)).mono
          Icc_subset_Ici_self)
    exact constant_of_has_deriv_right_zero hc hd t ⟨ht, le_rfl⟩


theorem recovered_le_one (h : IsSolution b a γ x y z) (hb : ContinuousOn b (Icc 0 1))
    (hy0 : 0 ≤ y 0) (hsum : x 0 + y 0 + z 0 = 1) {t : ℝ} (ht : 0 ≤ t) : z t ≤ 1 := by
  have h1 := h.add_add_eq ht
  have h2 := (h t ht).1.1
  have h3 := h.infected_nonneg hb hy0 ht
  linarith

theorem tendsto_infectionFree (h : IsSolution b a γ x y z) (ha : 0 ≤ a) (hγ : 0 < γ)
    (hb_pos : ∀ x ∈ Icc (0 : ℝ) 1, 0 < b x) (hb : ContinuousOn b (Icc 0 1)) (hy0 : 0 ≤ y 0)
    (hz0 : 0 ≤ z 0) (hsum : x 0 + y 0 + z 0 = 1) :
    ∃ xinf, Tendsto x atTop (𝓝 xinf) ∧ Tendsto y atTop (𝓝 0) ∧
      Tendsto z atTop (𝓝 (1 - xinf)) := by
  have hxa := h.antitoneOn_susceptible ha hb_pos hb hy0
  have hzm := h.monotoneOn_recovered hγ.le hb hy0
  have hmax : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t => le_max_right _ _
  have hX : Antitone fun t => x (max t 0) := fun s t hst =>
    hxa (hmax s) (hmax t) (max_le_max hst le_rfl)
  have hZ : Monotone fun t => z (max t 0) := fun s t hst =>
    hzm (hmax s) (hmax t) (max_le_max hst le_rfl)
  have hXb : BddBelow (range fun t => x (max t 0)) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact (h _ (hmax t)).1.1⟩
  have hZb : BddAbove (range fun t => z (max t 0)) :=
    ⟨1, by rintro _ ⟨t, rfl⟩; exact h.recovered_le_one hb hy0 hsum (hmax t)⟩
  have hev : ∀ᶠ t : ℝ in atTop, max t 0 = t := eventually_ge_atTop 0 |>.mono fun t ht =>
    max_eq_left ht
  set L := ⨅ t, x (max t 0)
  set M := ⨆ t, z (max t 0)
  have hxL : Tendsto x atTop (𝓝 L) :=
    (tendsto_atTop_ciInf hX hXb).congr' (hev.mono fun t ht => by simp only [ht])
  have hzM : Tendsto z atTop (𝓝 M) :=
    (tendsto_atTop_ciSup hZ hZb).congr' (hev.mono fun t ht => by simp only [ht])
  have hyeq : ∀ᶠ t in atTop, 1 - x t - z t = y t := (eventually_ge_atTop 0).mono fun t ht => by
    have := h.add_add_eq ht
    linarith
  have hyc : Tendsto y atTop (𝓝 (1 - L - M)) :=
    ((tendsto_const_nhds.sub hxL).sub hzM).congr' hyeq
  have hc : 1 - L - M = 0 := by
    have hc0 : 0 ≤ 1 - L - M := ge_of_tendsto hyc
      ((eventually_ge_atTop 0).mono fun t ht => h.infected_nonneg hb hy0 ht)
    by_contra hne
    have hcpos : 0 < 1 - L - M := lt_of_le_of_ne hc0 (Ne.symm hne)
    set c := 1 - L - M
    obtain ⟨T, hT⟩ := eventually_atTop.1 ((hyc.eventually (lt_mem_nhds (half_lt_self hcpos))).and
      (eventually_ge_atTop 0))
    have hT0 : 0 ≤ T := (hT T le_rfl).2
    have hw : MonotoneOn (fun t => z t - γ * (c / 2) * t) (Ici T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici T)
        ((h.continuousOn_recovered.mono (Ici_subset_Ici.2 hT0)).sub (by fun_prop)) ?_ ?_
      · rw [interior_Ici]
        intro t ht
        exact (((h.hasDerivAt_of_pos (hT0.trans_lt ht)).2.2).sub
          ((hasDerivAt_id' t).const_mul (γ * (c / 2)))).differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        have hd : HasDerivAt (fun t => z t - γ * (c / 2) * t) (γ * y t - γ * (c / 2) * 1) t :=
          ((h.hasDerivAt_of_pos (hT0.trans_lt ht)).2.2).sub
            ((hasDerivAt_id' t).const_mul (γ * (c / 2)))
        rw [hd.deriv, mul_one]
        have := (hT t ht.le).1
        have : γ * (c / 2) ≤ γ * y t := mul_le_mul_of_nonneg_left this.le hγ.le
        linarith
    set t₁ := T + 2 / (γ * (c / 2)) with ht₁
    have hpos : 0 < γ * (c / 2) := by positivity
    have ht₁T : T ≤ t₁ := le_add_of_nonneg_right (by positivity)
    have hmono := hw (mem_Ici.2 le_rfl) (mem_Ici.2 ht₁T) ht₁T
    simp only at hmono
    have hzT : 0 ≤ z T := by
      have h1 := hzm (mem_Ici.2 le_rfl) (mem_Ici.2 hT0) hT0
      linarith
    have hz1 := h.recovered_le_one hb hy0 hsum (hT0.trans ht₁T)
    have : γ * (c / 2) * t₁ = γ * (c / 2) * T + 2 := by
      rw [ht₁, mul_add, mul_div_cancel₀ _ hpos.ne']
    linarith
  refine ⟨L, hxL, hc ▸ hyc, ?_⟩
  have : M = 1 - L := by linarith
  rw [← this]
  exact hzM

end IsSolution

end Domains.Biology.Epidemiology.BehavioralFeedbackSIR
