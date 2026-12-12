/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-!
# Cycle-averaged growth of a phase-structured cell-cycle PDE

R. E. Nixson, H. M. Byrne, J. M. Pitt-Francis and P. K. Maini, "Characterising the behaviour of a
structured PDE model of the cell cycle in contrast to a corresponding ODE system", *Bulletin of
Mathematical Biology* 87 (2025), no. 7, article 93, doi:10.1007/s11538-025-01472-8, compare a
transport model of the cell cycle with a two-compartment ODE. This module carries the two models
and the elementary results about them.

Locators, read in the open-access full text: the transport model and its mitosis boundary
condition in §2 with the piecewise-constant speed (5) and the initial data (6); the phase
proportions (15) and (16); the cycle length `η₁`, the population (31), the growth rate (33) and
its average (34); the ODE (35) with its data (36), the growth identity (37), the steady
proportion (39) and the growth rate (40); and the matching relations (41), (42) and (49) with
Theorem 1.

The source's own solutions (11) to (14) are piecewise constant and jump along characteristics;
`IsCellCycleSolution` below is the classical formulation, which asks for a continuously
differentiable density on each open phase strip, so those solutions are not covered by it. The
results this graph does not prove are stated in
`WantedExt.Biology.CycleAveragedCellCyclePDEWanted`.
-/

namespace Domains.Biology.Dynamics.CycleAveragedCellCyclePDE

open Filter Topology

/-- The piecewise-constant progression speed of the source, its (5): cells move through `G₁`, the
positions `0 ≤ φ ≤ 1/2`, at speed `v₁ > 0` and through `S/G₂/M`, the positions `1/2 < φ ≤ 1`, at
speed `u > 0`. -/
structure IsTwoPhaseSpeed (v : ℝ → ℝ) (v₁ u : ℝ) : Prop where
  first_pos : 0 < v₁
  second_pos : 0 < u
  on_first : ∀ φ ∈ Set.Icc (0 : ℝ) (1 / 2), v φ = v₁
  on_second : ∀ φ ∈ Set.Ioc (1 / 2 : ℝ) 1, v φ = u

/-- The time a cell takes to traverse the cycle at the two-phase speed, `η₁ = 1/(2v₁) + 1/(2u)`. -/
noncomputable def cycleLength (v₁ u : ℝ) : ℝ := 1 / (2 * v₁) + 1 / (2 * u)

/-- A density `p φ t` of cells at cell-cycle position `φ ∈ [0, 1]` solving the transport model with
no death, `∂_t p + ∂_φ (v p) = 0`, with the mitosis boundary condition `v₁ p(0, t) = 2 u p(1, t)`
and the initial datum `p₀`.

The density is asked to be continuously differentiable on each open phase strip and continuous in
time up to `t = 0`, and continuous in position on `[0, 1/2]` and on `(1/2, 1]`, which ties the
values at `0`, at `1/2` and at `1` to the interior. Across the interface the flux matches: the
limit of `u p(ψ, t)` as `ψ` decreases to `1/2` equals `v₁ p(1/2, t)`, so the density itself jumps
by `v₁/u` there. Since the speed is constant on each phase, the conservation law reads
`∂_t p = -v φ ∂_φ p` away from the interface. -/
structure IsCellCycleSolution (p : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (v₁ u : ℝ) (p₀ : ℝ → ℝ) : Prop where
  initial : ∀ φ ∈ Set.Icc (0 : ℝ) 1, p φ 0 = p₀ φ
  continuous_time : ∀ φ ∈ Set.Icc (0 : ℝ) 1, ContinuousOn (fun t => p φ t) (Set.Ici 0)
  continuous_first : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun ψ => p ψ t) (Set.Icc 0 (1 / 2))
  continuous_second : ∀ t : ℝ, 0 ≤ t → ContinuousOn (fun ψ => p ψ t) (Set.Ioc (1 / 2) 1)
  smooth_first : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => p q.1 q.2)
    (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioi (0 : ℝ))
  smooth_second : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => p q.1 q.2)
    (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.Ioi (0 : ℝ))
  transport : ∀ t : ℝ, 0 < t → ∀ φ ∈ Set.Ioo (0 : ℝ) 1, φ ≠ 1 / 2 →
    HasDerivAt (fun s => p φ s) (-(v φ) * deriv (fun ψ => p ψ t) φ) t
  flux_interface : ∀ t : ℝ, 0 ≤ t →
    Tendsto (fun ψ => u * p ψ t) (𝓝[>] (1 / 2 : ℝ)) (𝓝 (v₁ * p (1 / 2) t))
  mitosis : ∀ t : ℝ, 0 ≤ t → v₁ * p 0 t = 2 * (u * p 1 t)

/-- The total population `N t = ∫₀¹ p φ t dφ`. -/
noncomputable def population (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := ∫ φ in (0 : ℝ)..1, p φ t

/-- The proportion of the population in `G₁`, the positions `0 ≤ φ ≤ 1/2`, the source's (15). -/
noncomputable def firstPhaseProportion (p : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ φ in (0 : ℝ)..(1 / 2), p φ t) / population p t

/-- The cycle-averaged exponential growth rate `β̄ = log 2 / η₁` of the transport model, the
source's (34). -/
noncomputable def cycleAveragedRate (v₁ u : ℝ) : ℝ := Real.log 2 / cycleLength v₁ u

/-- In the two-phase speed the cycle-averaged rate is `2 u v₁ log 2 / (u + v₁)`. -/
theorem cycleAveragedRate_eq (v₁ u : ℝ) (hv₁ : 0 < v₁) (hu : 0 < u) :
    cycleAveragedRate v₁ u = 2 * u * v₁ * Real.log 2 / (u + v₁) := by
  have hsum : u + v₁ ≠ 0 := by positivity
  rw [cycleAveragedRate, cycleLength]
  field_simp

/-- The comparison two-compartment ODE model of the source's (35), `G₁' = -k₁ G₁ + 2 k₂ G₂` and
`G₂' = k₁ G₁ - k₂ G₂`, with transition rates `k₁, k₂ > 0` and the nonnegative initial
compartments of (36). That they are not both zero is added here, since the phase proportion
is undefined for the zero solution. -/
structure IsTwoCompartmentSolution (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ) : Prop where
  first_pos : 0 < k₁
  second_pos : 0 < k₂
  first_initial : 0 ≤ G₁ 0
  second_initial : 0 ≤ G₂ 0
  initial_pos : 0 < G₁ 0 + G₂ 0
  first_deriv : ∀ t : ℝ, HasDerivAt G₁ (-k₁ * G₁ t + 2 * k₂ * G₂ t) t
  second_deriv : ∀ t : ℝ, HasDerivAt G₂ (k₁ * G₁ t - k₂ * G₂ t) t

/-- The dominant eigenvalue of the two-compartment rate matrix, the source's (40),
`λ₊ = (-(k₁ + k₂) + √(k₁² + 6 k₁ k₂ + k₂²)) / 2`. -/
noncomputable def dominantEigenvalue (k₁ k₂ : ℝ) : ℝ :=
  (-(k₁ + k₂) + Real.sqrt (k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2)) / 2

/-- The dominant eigenvalue is a root of the characteristic polynomial of the two-compartment rate
matrix, `λ² + (k₁ + k₂) λ - k₁ k₂ = 0`. -/
theorem dominantEigenvalue_isRoot (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dominantEigenvalue k₁ k₂ ^ 2 + (k₁ + k₂) * dominantEigenvalue k₁ k₂ - k₁ * k₂ = 0 := by
  have hdisc : (0 : ℝ) ≤ k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2 := by positivity
  have hsq : Real.sqrt (k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2) ^ 2 = k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2 :=
    Real.sq_sqrt hdisc
  rw [dominantEigenvalue]
  nlinarith [hsq]

/-- The dominant eigenvalue is smaller than the first rate. -/
theorem dominantEigenvalue_lt_first (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dominantEigenvalue k₁ k₂ < k₁ := by
  have hroot := dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂
  nlinarith [hroot, sq_nonneg (dominantEigenvalue k₁ k₂ - k₁),
    sq_nonneg (dominantEigenvalue k₁ k₂ + k₁)]

/-- The second rate is determined by the first and the growth rate: `k₂ = λ₊ (λ₊ + k₁)/(k₁ - λ₊)`.
This is the source's matching relation; its printed (42) and (49), which give
`k₂ = λ₊ (1 + 2 k₁)/(2 (k₁ - λ₊))`, disagree with its own steady state and with its numbers, where
`k₁ = 0.11455` goes with `k₂ = 0.05541`, and the relation derived here is the one that reproduces
them. -/
theorem secondRate_eq (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    k₂ = dominantEigenvalue k₁ k₂ * (dominantEigenvalue k₁ k₂ + k₁) /
      (k₁ - dominantEigenvalue k₁ k₂) := by
  have hroot := dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂
  have hlt := dominantEigenvalue_lt_first k₁ k₂ hk₁ hk₂
  have hne : k₁ - dominantEigenvalue k₁ k₂ ≠ 0 := by linarith
  field_simp
  nlinarith [hroot]

/-- The source's Theorem 1, with the matching relation corrected: at fixed speeds the growth rate
`λ₊` does not depend on the initial phase ratio, so two ratios giving the same first rate give the
same second rate. -/
theorem secondRate_eq_of_firstRate_eq (k₁ k₂ : ℝ → ℝ) (lam : ℝ)
    (hfirst : ∀ s : ℝ, 0 < k₁ s) (hsecond : ∀ s : ℝ, 0 < k₂ s)
    (hlam : ∀ s : ℝ, dominantEigenvalue (k₁ s) (k₂ s) = lam)
    (s₁ s₂ : ℝ) (hs : k₁ s₁ = k₁ s₂) :
    k₂ s₁ = k₂ s₂ := by
  rw [secondRate_eq (k₁ s₁) (k₂ s₁) (hfirst s₁) (hsecond s₁),
    secondRate_eq (k₁ s₂) (k₂ s₂) (hfirst s₂) (hsecond s₂), hlam s₁, hlam s₂, hs]

/-- The dominant eigenvalue is positive. -/
theorem dominantEigenvalue_pos (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    0 < dominantEigenvalue k₁ k₂ := by
  have hsum : (0 : ℝ) ≤ k₁ + k₂ := by positivity
  have hlt : Real.sqrt ((k₁ + k₂) ^ 2) < Real.sqrt (k₁ ^ 2 + 6 * k₁ * k₂ + k₂ ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  rw [Real.sqrt_sq hsum] at hlt
  rw [dominantEigenvalue]
  linarith

/-- The subdominant eigenvalue, the other root of the characteristic polynomial. -/
noncomputable def subdominantEigenvalue (k₁ k₂ : ℝ) : ℝ :=
  -(k₁ + k₂) - dominantEigenvalue k₁ k₂

theorem subdominantEigenvalue_isRoot (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    subdominantEigenvalue k₁ k₂ ^ 2 + (k₁ + k₂) * subdominantEigenvalue k₁ k₂ - k₁ * k₂ = 0 := by
  have hroot := dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂
  rw [subdominantEigenvalue]
  nlinarith [hroot]

theorem subdominantEigenvalue_lt_dominant (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    subdominantEigenvalue k₁ k₂ < dominantEigenvalue k₁ k₂ := by
  have hpos := dominantEigenvalue_pos k₁ k₂ hk₁ hk₂
  rw [subdominantEigenvalue]
  linarith

/-- The eigen-combination `w_λ = k₁ G₁ + (λ + k₁) G₂` of a solution, for a root `λ` of the
characteristic polynomial, grows exponentially at rate `λ`. -/
theorem eigenCombination_eq (G₁ G₂ : ℝ → ℝ) (k₁ k₂ lam : ℝ)
    (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂)
    (hroot : lam ^ 2 + (k₁ + k₂) * lam - k₁ * k₂ = 0) (t : ℝ) :
    k₁ * G₁ t + (lam + k₁) * G₂ t =
      (k₁ * G₁ 0 + (lam + k₁) * G₂ 0) * Real.exp (lam * t) := by
  set w : ℝ → ℝ := fun s => k₁ * G₁ s + (lam + k₁) * G₂ s with hw
  have hderiv : ∀ s : ℝ, HasDerivAt w (lam * w s) s := by
    intro s
    have h₁ := h.first_deriv s
    have h₂ := h.second_deriv s
    have hsum := (h₁.const_mul k₁).add (h₂.const_mul (lam + k₁))
    have hval : lam * w s
        = k₁ * (-k₁ * G₁ s + 2 * k₂ * G₂ s) + (lam + k₁) * (k₁ * G₁ s - k₂ * G₂ s) := by
      simp only [hw]
      linear_combination (G₂ s) * hroot
    rw [hval]
    exact hsum
  have hconst : ∀ s : ℝ, w s * Real.exp (-(lam * s)) = w 0 * Real.exp (-(lam * 0)) := by
    have hzero : ∀ s : ℝ, HasDerivAt (fun r => w r * Real.exp (-(lam * r))) 0 s := by
      intro s
      have hexp : HasDerivAt (fun r => Real.exp (-(lam * r)))
          (-(Real.exp (-(lam * s)) * lam)) s := by
        simpa using (((hasDerivAt_id s).const_mul lam).neg.exp)
      have hmul := (hderiv s).mul hexp
      convert hmul using 1
      ring
    intro s
    exact is_const_of_deriv_eq_zero (fun r => (hzero r).differentiableAt)
      (fun r => (hzero r).deriv) s 0
  have h0 := hconst t
  rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
  have hmul : Real.exp (-(lam * t)) * Real.exp (lam * t) = 1 := by
    rw [← Real.exp_add]
    simp
  calc k₁ * G₁ t + (lam + k₁) * G₂ t
      = w t * (Real.exp (-(lam * t)) * Real.exp (lam * t)) := by rw [hmul]; simp [hw]
    _ = w t * Real.exp (-(lam * t)) * Real.exp (lam * t) := by ring
    _ = (k₁ * G₁ 0 + (lam + k₁) * G₂ 0) * Real.exp (lam * t) := by rw [h0]


/-- The two roots multiply to `-k₁ k₂`. -/
theorem dominant_mul_subdominant (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    dominantEigenvalue k₁ k₂ * subdominantEigenvalue k₁ k₂ = -(k₁ * k₂) := by
  have hroot := dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂
  rw [subdominantEigenvalue]
  linear_combination -hroot

theorem subdominantEigenvalue_neg (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    subdominantEigenvalue k₁ k₂ < 0 := by
  have hpos := dominantEigenvalue_pos k₁ k₂ hk₁ hk₂
  have : (0 : ℝ) < k₁ + k₂ := by positivity
  rw [subdominantEigenvalue]; linarith

/-- The exponential form of a two-compartment solution: the total population is
`e^{λ₊ t}` times a factor that converges to a positive constant. -/
theorem total_eq (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ) (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) (t : ℝ) :
    G₁ t + G₂ t = Real.exp (dominantEigenvalue k₁ k₂ * t) *
      ((-subdominantEigenvalue k₁ k₂ * (k₁ * G₁ 0 + (dominantEigenvalue k₁ k₂ + k₁) * G₂ 0)
        + dominantEigenvalue k₁ k₂ * (k₁ * G₁ 0 + (subdominantEigenvalue k₁ k₂ + k₁) * G₂ 0)
          * Real.exp ((subdominantEigenvalue k₁ k₂ - dominantEigenvalue k₁ k₂) * t))
        / (k₁ * (dominantEigenvalue k₁ k₂ - subdominantEigenvalue k₁ k₂))) := by
  have hk₁ := h.first_pos
  have hk₂ := h.second_pos
  set lam := dominantEigenvalue k₁ k₂ with hlam
  set mu := subdominantEigenvalue k₁ k₂ with hmu
  have hd : mu < lam := subdominantEigenvalue_lt_dominant k₁ k₂ hk₁ hk₂
  have hup := eigenCombination_eq G₁ G₂ k₁ k₂ lam h (dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂) t
  have hdown := eigenCombination_eq G₁ G₂ k₁ k₂ mu h (subdominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂) t
  have hsplit : Real.exp (mu * t) = Real.exp (lam * t) * Real.exp ((mu - lam) * t) := by
    rw [← Real.exp_add]; ring_nf
  have hne : k₁ * (lam - mu) ≠ 0 := by
    have : 0 < lam - mu := by linarith
    positivity
  rw [hsplit] at hdown
  set E := Real.exp (lam * t) with hE
  set F := Real.exp ((mu - lam) * t) with hF
  rw [← mul_div_assoc, eq_div_iff hne]
  linear_combination (-mu) * hup + lam * hdown

/-- The ODE population grows at the dominant eigenvalue. -/
theorem tendsto_log_total (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ)
    (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) :
    Filter.Tendsto (fun t => Real.log (G₁ t + G₂ t) / t) Filter.atTop
      (nhds (dominantEigenvalue k₁ k₂)) := by
  have hk₁ := h.first_pos
  have hk₂ := h.second_pos
  set lam := dominantEigenvalue k₁ k₂ with hlam
  set mu := subdominantEigenvalue k₁ k₂ with hmu
  have hlampos : 0 < lam := dominantEigenvalue_pos k₁ k₂ hk₁ hk₂
  have hmuneg : mu < 0 := subdominantEigenvalue_neg k₁ k₂ hk₁ hk₂
  have hdpos : 0 < lam - mu := by linarith
  set A := k₁ * G₁ 0 + (lam + k₁) * G₂ 0 with hA
  set B := k₁ * G₁ 0 + (mu + k₁) * G₂ 0 with hB
  have hApos : 0 < A := by
    have h1 := h.first_initial
    have h2 := h.second_initial
    have h3 := h.initial_pos
    rw [hA]
    nlinarith
  set c : ℝ → ℝ := fun t => (-mu * A + lam * B * Real.exp ((mu - lam) * t)) / (k₁ * (lam - mu))
    with hc
  have hc₀ : Filter.Tendsto c Filter.atTop (nhds (-mu * A / (k₁ * (lam - mu)))) := by
    have hexp : Filter.Tendsto (fun t : ℝ => Real.exp ((mu - lam) * t)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ => (lam - mu) * t) Filter.atTop Filter.atTop :=
        Filter.Tendsto.const_mul_atTop hdpos Filter.tendsto_id
      have h2 : Filter.Tendsto (fun t : ℝ => (mu - lam) * t) Filter.atTop Filter.atBot :=
        (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun t => by
          simp only [Function.comp_apply]; ring
      exact (Real.tendsto_exp_atBot.comp h2).congr fun t => by simp only [Function.comp_apply]
    have := ((hexp.const_mul (lam * B)).const_add (-mu * A)).div_const (k₁ * (lam - mu))
    simpa [hc] using this
  have hcpos : 0 < -mu * A / (k₁ * (lam - mu)) := by
    have : 0 < -mu := by linarith
    positivity
  have heq : ∀ t : ℝ, G₁ t + G₂ t = Real.exp (lam * t) * c t := by
    intro t; simpa [hc, hA, hB, hlam, hmu] using total_eq G₁ G₂ k₁ k₂ h t
  have hev : ∀ᶠ t : ℝ in Filter.atTop, 0 < c t :=
    hc₀.eventually (eventually_gt_nhds hcpos)
  have hlog : ∀ᶠ t : ℝ in Filter.atTop,
      Real.log (G₁ t + G₂ t) / t = lam + Real.log (c t) / t := by
    filter_upwards [hev, Filter.eventually_gt_atTop (0 : ℝ)] with t hct ht
    rw [heq t, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt hct), Real.log_exp]
    field_simp
  have hlogc : Filter.Tendsto (fun t => Real.log (c t) / t) Filter.atTop (nhds 0) :=
    Filter.Tendsto.div_atTop ((Real.continuousAt_log (ne_of_gt hcpos)).tendsto.comp hc₀)
      Filter.tendsto_id
  have := (tendsto_const_nhds (x := lam) (f := Filter.atTop (α := ℝ))).add hlogc
  rw [add_zero] at this
  exact this.congr' (hlog.mono fun t ht => ht.symm)

/-- The second compartment in exponential form. -/
theorem second_eq (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ) (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) (t : ℝ) :
    G₂ t = Real.exp (dominantEigenvalue k₁ k₂ * t) *
      (((k₁ * G₁ 0 + (dominantEigenvalue k₁ k₂ + k₁) * G₂ 0)
        - (k₁ * G₁ 0 + (subdominantEigenvalue k₁ k₂ + k₁) * G₂ 0)
          * Real.exp ((subdominantEigenvalue k₁ k₂ - dominantEigenvalue k₁ k₂) * t))
        / (dominantEigenvalue k₁ k₂ - subdominantEigenvalue k₁ k₂)) := by
  have hk₁ := h.first_pos
  have hk₂ := h.second_pos
  set lam := dominantEigenvalue k₁ k₂ with hlam
  set mu := subdominantEigenvalue k₁ k₂ with hmu
  have hd : mu < lam := subdominantEigenvalue_lt_dominant k₁ k₂ hk₁ hk₂
  have hne : lam - mu ≠ 0 := by intro hzero; linarith [sub_eq_zero.mp hzero]
  have hup := eigenCombination_eq G₁ G₂ k₁ k₂ lam h (dominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂) t
  have hdown := eigenCombination_eq G₁ G₂ k₁ k₂ mu h (subdominantEigenvalue_isRoot k₁ k₂ hk₁ hk₂) t
  have hsplit : Real.exp (mu * t) = Real.exp (lam * t) * Real.exp ((mu - lam) * t) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit] at hdown
  set E := Real.exp (lam * t) with hE
  set F := Real.exp ((mu - lam) * t) with hF
  rw [← mul_div_assoc, eq_div_iff hne]
  linear_combination hup - hdown

/-- The second-compartment proportion of the ODE converges to the source's steady value (39),
`λ₊ / k₂`, for every admissible initial condition. -/
theorem tendsto_second_proportion (G₁ G₂ : ℝ → ℝ) (k₁ k₂ : ℝ)
    (h : IsTwoCompartmentSolution G₁ G₂ k₁ k₂) :
    Filter.Tendsto (fun t => G₂ t / (G₁ t + G₂ t)) Filter.atTop
      (nhds (dominantEigenvalue k₁ k₂ / k₂)) := by
  have hk₁ := h.first_pos
  have hk₂ := h.second_pos
  set lam := dominantEigenvalue k₁ k₂ with hlam
  set mu := subdominantEigenvalue k₁ k₂ with hmu
  have hlampos : 0 < lam := dominantEigenvalue_pos k₁ k₂ hk₁ hk₂
  have hmuneg : mu < 0 := subdominantEigenvalue_neg k₁ k₂ hk₁ hk₂
  have hdpos : 0 < lam - mu := by linarith
  have hprod : lam * mu = -(k₁ * k₂) := dominant_mul_subdominant k₁ k₂ hk₁ hk₂
  set A := k₁ * G₁ 0 + (lam + k₁) * G₂ 0 with hA
  set B := k₁ * G₁ 0 + (mu + k₁) * G₂ 0 with hB
  have hApos : 0 < A := by
    have h1 := h.first_initial
    have h2 := h.second_initial
    have h3 := h.initial_pos
    rw [hA]; nlinarith
  set c : ℝ → ℝ := fun t => (-mu * A + lam * B * Real.exp ((mu - lam) * t)) / (k₁ * (lam - mu))
    with hc
  set n : ℝ → ℝ := fun t => (A - B * Real.exp ((mu - lam) * t)) / (lam - mu) with hn
  have hexp : Filter.Tendsto (fun t : ℝ => Real.exp ((mu - lam) * t)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ => (lam - mu) * t) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hdpos Filter.tendsto_id
    have h2 : Filter.Tendsto (fun t : ℝ => (mu - lam) * t) Filter.atTop Filter.atBot :=
      (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun t => by
        simp only [Function.comp_apply]; ring
    exact (Real.tendsto_exp_atBot.comp h2).congr fun t => by simp only [Function.comp_apply]
  have hc₀ : Filter.Tendsto c Filter.atTop (nhds (-mu * A / (k₁ * (lam - mu)))) := by
    have := ((hexp.const_mul (lam * B)).const_add (-mu * A)).div_const (k₁ * (lam - mu))
    simpa [hc] using this
  have hn₀ : Filter.Tendsto n Filter.atTop (nhds (A / (lam - mu))) := by
    have := ((hexp.const_mul B).const_sub A).div_const (lam - mu)
    simpa [hn] using this
  have hcpos : 0 < -mu * A / (k₁ * (lam - mu)) := by
    have : 0 < -mu := by linarith
    positivity
  have hratio : ∀ᶠ t : ℝ in Filter.atTop, G₂ t / (G₁ t + G₂ t) = n t / c t := by
    filter_upwards [hc₀.eventually (eventually_gt_nhds hcpos)] with t hct
    have h2 : G₂ t = Real.exp (lam * t) * n t := by
      simpa [hn, hA, hB, hlam, hmu] using second_eq G₁ G₂ k₁ k₂ h t
    have h1 : G₁ t + G₂ t = Real.exp (lam * t) * c t := by
      simpa [hc, hA, hB, hlam, hmu] using total_eq G₁ G₂ k₁ k₂ h t
    rw [h1, h2, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
  have hlim := hn₀.div hc₀ (ne_of_gt hcpos)
  have hval : A / (lam - mu) / (-mu * A / (k₁ * (lam - mu))) = lam / k₂ := by
    have hAne : A ≠ 0 := ne_of_gt hApos
    have hmune : mu ≠ 0 := ne_of_lt hmuneg
    have hdne : lam - mu ≠ 0 := ne_of_gt hdpos
    field_simp
    linarith [hprod]
  rw [hval] at hlim
  exact hlim.congr' (hratio.mono fun t ht => ht.symm)

end Domains.Biology.Dynamics.CycleAveragedCellCyclePDE
