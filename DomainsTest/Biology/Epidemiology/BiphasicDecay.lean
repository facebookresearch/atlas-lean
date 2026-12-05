/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.BiphasicDecay
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the two-compartment biphasic decay model

Concrete values of `systemMatrix`, `Observation.curve`, `Observation.measuredInput`,
`ApparentParams.curve` and `apparent`; an explicit solution of the model; witnesses that the
hypotheses of `biphasic_decay_identifiability` are satisfiable; the biphasic form with the input
`e^{-2t}` computed in closed form from the theorem; and instances of its other clauses.
-/

open Real Set

namespace DomainsTest.Biology.Epidemiology.BiphasicDecay

open Domains.Biology.Epidemiology.BiphasicDecay

/-- The system matrix of `(θ₁, θ₂, δ₁, δ₂) = (3, 1, 1, 2)`. -/
example : systemMatrix ⟨3, 1, 1, 2, 1, 1, 1⟩ = !![-4, 2; 1, -3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [systemMatrix]

/-- The observed curves and measured inputs of the two observations. -/
example (p : Params) (u E₁ E₂ : ℝ → ℝ) (t : ℝ) :
    Observation.total.curve E₁ E₂ t = E₁ t + E₂ t ∧ Observation.labile.curve E₁ E₂ t = E₁ t ∧
      Observation.total.measuredInput p u t = u t ∧
      Observation.labile.measuredInput p u t = p.η * u t :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- At `t = 0` the biphasic form is the initial observed population `d`. -/
example (υ : ℝ → ℝ) : (⟨3, 1, 1 / 4, 2, 1 / 2⟩ : ApparentParams).curve υ 0 = 2 := by
  simp [ApparentParams.curve]

/-- The apparent parameters of `E₁` for `(θ₁, θ₂, δ₁, δ₂, ω, ρ, η) = (3, 1, 0, 1, 3, 2/3, 1)`,
whose system matrix has eigenvalues `-3` and `-2`, are `(3, 2, 1/2, 2, 1)`. -/
example : apparent .labile ⟨3, 1, 0, 1, 3, 2 / 3, 1⟩ = ⟨3, 2, 1 / 2, 2, 1⟩ := by
  have hs : √((-(3 + 0) + -(1 + 1) : ℝ) ^ 2 - 4 * (-(3 + 0) * -(1 + 1) - 1 * 0)) = 1 := by
    norm_num
  simp only [apparent, fastRate, slowRate,
    MathlibExt.Biology.Dynamics.TuringBranches.leadingEigenvalue, systemMatrix,
    Matrix.trace_fin_two_of, Matrix.det_fin_two_of, hs, initialRate, inputRate, initialAmount,
    ApparentParams.mk.injEq]
  norm_num

/-- With `θ₁ < θ₂` the fast apparent rate is `θ₂`: for `(1, 3, 0, 0, 1, 1/4, 1/3)` (population
heterogeneity) the apparent parameters of `E` are `(3, 1, 3/4, 1, 2/3)`, so `c = 1 - ρ` and
`h = 1 - η`. -/
example : apparent .total ⟨1, 3, 0, 0, 1, 1 / 4, 1 / 3⟩ = ⟨3, 1, 3 / 4, 1, 2 / 3⟩ := by
  have hs : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [apparent, fastRate, slowRate,
    MathlibExt.Biology.Dynamics.TuringBranches.leadingEigenvalue, systemMatrix,
    Matrix.trace_fin_two_of, Matrix.det_fin_two_of, initialRate, inputRate, initialAmount,
    ApparentParams.mk.injEq]
  norm_num [hs]

/-- The apparent rates are `a = (S + √D) / 2` and `b = (S - √D) / 2` with
`S = θ₁ + θ₂ + δ₁ + δ₂` and `D = (θ₁ + δ₁ - θ₂ - δ₂) ^ 2 + 4 δ₁ δ₂`, for every parameter set. -/
example (Y : Observation) (p : Params) :
    (apparent Y p).a = (p.θ₁ + p.θ₂ + p.δ₁ + p.δ₂ +
      √((p.θ₁ + p.δ₁ - p.θ₂ - p.δ₂) ^ 2 + 4 * p.δ₁ * p.δ₂)) / 2 ∧
    (apparent Y p).b = (p.θ₁ + p.θ₂ + p.δ₁ + p.δ₂ -
      √((p.θ₁ + p.δ₁ - p.θ₂ - p.δ₂) ^ 2 + 4 * p.δ₁ * p.δ₂)) / 2 := by
  have hD : (systemMatrix p).trace ^ 2 - 4 * (systemMatrix p).det =
      (p.θ₁ + p.δ₁ - p.θ₂ - p.δ₂) ^ 2 + 4 * p.δ₁ * p.δ₂ := by
    simp only [systemMatrix, Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    ring
  have htr : (systemMatrix p).trace = -(p.θ₁ + p.θ₂ + p.δ₁ + p.δ₂) := by
    simp only [systemMatrix, Matrix.trace_fin_two_of]
    ring
  simp only [apparent, fastRate, slowRate,
    MathlibExt.Biology.Dynamics.TuringBranches.leadingEigenvalue]
  rw [hD, htr]
  constructor <;> ring

/-- The source's expression `(δ₂ / ρ + θ₂ - a) / (b - a)` for `c` when `E₁` is observed
(Eq. (9) of Brouwer et al.) is the `c` of `apparent`, for every parameter set. -/
example (p : Params) :
    (apparent .labile p).c =
      (p.δ₂ / p.ρ + p.θ₂ - (apparent .labile p).a) /
        ((apparent .labile p).b - (apparent .labile p).a) := by
  have hab : (apparent .labile p).a + (apparent .labile p).b = p.θ₁ + p.θ₂ + p.δ₁ + p.δ₂ := by
    simp only [apparent, fastRate, slowRate, systemMatrix, Matrix.trace_fin_two_of]
    ring
  have hnum : initialRate .labile p - (apparent .labile p).b =
      -(p.δ₂ / p.ρ + p.θ₂ - (apparent .labile p).a) := by
    simp only [initialRate]
    linear_combination -hab
  change (initialRate .labile p - slowRate p) / (fastRate p - slowRate p) = _
  change initialRate .labile p - (apparent .labile p).b = _ at hnum
  rw [show slowRate p = (apparent .labile p).b from rfl,
    show fastRate p = (apparent .labile p).a from rfl, hnum,
    show (apparent .labile p).a - (apparent .labile p).b =
      -((apparent .labile p).b - (apparent .labile p).a) by ring, neg_div_neg_eq]

/-- Likewise the source's `(δ₂ / η + θ₂ - a) / (b - a)` is the `h` of `apparent` when `E₁` is
observed, for every parameter set. -/
example (p : Params) :
    (apparent .labile p).h =
      (p.δ₂ / p.η + p.θ₂ - (apparent .labile p).a) /
        ((apparent .labile p).b - (apparent .labile p).a) := by
  have hab : (apparent .labile p).a + (apparent .labile p).b = p.θ₁ + p.θ₂ + p.δ₁ + p.δ₂ := by
    simp only [apparent, fastRate, slowRate, systemMatrix, Matrix.trace_fin_two_of]
    ring
  have hnum : inputRate .labile p - (apparent .labile p).b =
      -(p.δ₂ / p.η + p.θ₂ - (apparent .labile p).a) := by
    simp only [inputRate]
    linear_combination -hab
  change (inputRate .labile p - slowRate p) / (fastRate p - slowRate p) = _
  change inputRate .labile p - (apparent .labile p).b = _ at hnum
  rw [show slowRate p = (apparent .labile p).b from rfl,
    show fastRate p = (apparent .labile p).a from rfl, hnum,
    show (apparent .labile p).a - (apparent .labile p).b =
      -((apparent .labile p).b - (apparent .labile p).a) by ring, neg_div_neg_eq]

/-- `E₁(t) = e^{-2t}`, `E₂ = 0` solves the model with `θ₁ = 2`, `δ₁ = δ₂ = 0`, `ω = ρ = 1` and no
input. -/
example : IsSolution ⟨2, 1, 0, 0, 1, 1, 0⟩ 0 (fun t => exp (-2 * t)) fun _ => 0 := by
  refine ⟨by simp, by simp, fun t _ => ?_, fun t _ => ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (-2)).exp
    refine HasDerivAt.hasDerivWithinAt ?_
    convert h using 1
    simp only [Pi.zero_apply]
    ring
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert hasDerivAt_const t (0 : ℝ) using 1
    simp

/-- A parameter set that is nondegenerate for both observations. -/
example : Nondegenerate .total ⟨3, 1, 1, 2, 1, 1 / 2, 1 / 2⟩ ∧
    Nondegenerate .labile ⟨3, 1, 1, 2, 1, 1 / 2, 1 / 2⟩ := by
  refine ⟨⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩, by norm_num, ?_⟩, ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩, by norm_num, ?_⟩⟩
  · change (3 : ℝ) ≠ 1
    norm_num
  · change (2 : ℝ) ≠ 0
    norm_num

/-- With `θ₁ = θ₂`, a parameter set is not nondegenerate for `E`. -/
example (p : Params) (h : p.θ₁ = p.θ₂) : ¬ Nondegenerate .total p := fun hp => hp.2.2 h

/-- The model has a solution for the parameters `(3, 1, 0, 0, 2, 1/4, 1/2)` and the input
`e^{-2t}`, and every such solution has `E(t) = 2 e^{-t}`, which is the biphasic form of
`(3, 1, 1/4, 2, 1/2)` with that input; so the biphasic form is computed in closed form. -/
example : (∃ E₁ E₂, IsSolution ⟨3, 1, 0, 0, 2, 1 / 4, 1 / 2⟩ (fun t => exp (-2 * t)) E₁ E₂) ∧
    ∀ t, 0 ≤ t → (⟨3, 1, 1 / 4, 2, 1 / 2⟩ : ApparentParams).curve (fun s => exp (-2 * s)) t =
      2 * exp (-t) := by
  obtain ⟨hW, hP1, -, -, hEx2, -⟩ := biphasic_decay_identifiability
  dsimp only at hEx2
  obtain ⟨⟨hcont, -⟩, hnd, -, happ, -, hE, -⟩ := hEx2
  obtain ⟨⟨E₁, E₂, h⟩, -⟩ := hW _ _ hcont.continuousOn
  refine ⟨⟨E₁, E₂, h⟩, fun t ht => ?_⟩
  have hP := hP1 .total _ hnd
  dsimp only at hP
  obtain ⟨-, -, -, -, -, -, -, hform⟩ := hP
  have hf := hform _ hcont.continuousOn (fun h => by cases h) E₁ E₂ h t ht
  rw [happ] at hf
  rw [← hE E₁ E₂ h t ht]
  exact hf.symm

/-- The unforced curve of `(3, 1, 0, 0, 2, 1/4, 1/2)`, whose `c = 1/4` is neither `0` nor `1`,
determines `(a, b, c, d) = (3, 1, 1/4, 2)` among all parameter sets nondegenerate for `E`. -/
example (p' : Params) (hp' : Nondegenerate .total p') (E₁ E₂ F₁ F₂ : ℝ → ℝ)
    (hE : IsSolution ⟨3, 1, 0, 0, 2, 1 / 4, 1 / 2⟩ 0 E₁ E₂) (hF : IsSolution p' 0 F₁ F₂)
    (h : EqOn (Observation.total.curve E₁ E₂) (Observation.total.curve F₁ F₂) (Ici 0)) :
    (apparent .total p').a = 3 ∧ (apparent .total p').b = 1 ∧ (apparent .total p').c = 1 / 4 ∧
      (apparent .total p').d = 2 := by
  obtain ⟨-, -, hP2, -, hEx2, -⟩ := biphasic_decay_identifiability
  dsimp only at hEx2
  obtain ⟨-, hnd, -, happ, -⟩ := hEx2
  have hP := hP2 .total _ p' hnd hp'
  dsimp only at hP
  rw [happ] at hP
  exact (hP (by norm_num) (by norm_num)).1 E₁ E₂ F₁ F₂ hE hF h

/-- The apparent parameters `(3, 1, 1/4, 2, 1/2)` have `c ∉ {0, 1}` and are shared by infinitely
many parameter sets that are nondegenerate for `E`. -/
example : {p' | Nondegenerate .total p' ∧ (Observation.total = .labile → 0 < p'.η ∧ p'.η ≤ 1) ∧
    apparent .total p' = ⟨3, 1, 1 / 4, 2, 1 / 2⟩}.Infinite := by
  obtain ⟨-, -, -, -, hEx2, hP3, -⟩ := biphasic_decay_identifiability
  dsimp only at hEx2
  obtain ⟨-, hnd, -, happ, -⟩ := hEx2
  have := hP3 .total _ hnd fun h => by cases h
  rwa [happ] at this

/-- A parameter set nondegenerate for `E₁` with `0 < η ≤ 1` shares its apparent parameters with
infinitely many others. -/
example : {p' | Nondegenerate .labile p' ∧ (Observation.labile = .labile → 0 < p'.η ∧ p'.η ≤ 1) ∧
    apparent .labile p' = apparent .labile ⟨3, 1, 1, 2, 1, 1 / 2, 1 / 2⟩}.Infinite := by
  obtain ⟨-, -, -, -, -, hP3, -⟩ := biphasic_decay_identifiability
  refine hP3 .labile _ ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num⟩, by norm_num, ?_⟩ fun _ => ⟨by norm_num, by norm_num⟩
  change (2 : ℝ) ≠ 0
  norm_num

/-- `(a, b, c, d, h) = (3, 1, 1/2, 1, 1/2)` is the apparent parameter set of `E₁` for a parameter
set nondegenerate for `E₁` with `0 < η ≤ 1`. -/
example : ∃ p, Nondegenerate .labile p ∧ (Observation.labile = .labile → 0 < p.η ∧ p.η ≤ 1) ∧
    apparent .labile p = ⟨3, 1, 1 / 2, 1, 1 / 2⟩ := by
  obtain ⟨-, -, -, -, -, -, -, hP3, -⟩ := biphasic_decay_identifiability
  exact hP3 .labile ⟨3, 1, 1 / 2, 1, 1 / 2⟩ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The measurement of `E` for `(3, 1, 0, 0, 2, 1/4, 1/2)` with input `e^{-2t}` is also a
measurement of `E₁` for other parameters with the same measured input. -/
example : ∃ (p' : Params) (u' : ℝ → ℝ), Nondegenerate .labile p' ∧ 0 < p'.η ∧ p'.η ≤ 1 ∧
    ContinuousOn u' (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ u' t) ∧
    EqOn (Observation.labile.measuredInput p' u') (fun t => exp (-2 * t)) (Ici 0) ∧
    ∀ E₁ E₂ F₁ F₂, IsSolution ⟨3, 1, 0, 0, 2, 1 / 4, 1 / 2⟩ (fun t => exp (-2 * t)) E₁ E₂ →
      IsSolution p' u' F₁ F₂ →
      EqOn (Observation.total.curve E₁ E₂) (Observation.labile.curve F₁ F₂) (Ici 0) := by
  obtain ⟨-, -, -, -, hEx2, -, -, -, hP4, -⟩ := biphasic_decay_identifiability
  dsimp only at hEx2
  obtain ⟨⟨hcont, hpos⟩, hnd, -⟩ := hEx2
  exact hP4 _ _ hnd (by norm_num) (by norm_num) hcont.continuousOn fun t _ => (hpos t).le

end DomainsTest.Biology.Epidemiology.BiphasicDecay
