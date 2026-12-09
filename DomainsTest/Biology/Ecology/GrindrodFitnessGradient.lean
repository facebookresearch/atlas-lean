/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.GrindrodFitnessGradient
import Mathlib.Tactic.NormNum

/-! # Tests for Grindrod's two-species fitness-gradient dispersal model

* The fecundity of a concrete choice of parameters.
* The interaction types on concrete parameter signs: competition (`A₂ > 0`, `a₂ > 0`),
  intraguild predation (`A₂ > 0`, `a₂ < 0`) and predator–prey (`A₂ = 0`, `a₂ < 0`), and that the
  three types exclude one another.
* Uses of `grindrodFitnessGradientDispersal`: the balance law for the total population, the zero
  boundary flux, and the velocity for `ε = 0`.
-/

namespace DomainsTest.Biology.Ecology.GrindrodFitnessGradient

open MeasureTheory WantedExt.Biology.GrindrodFitnessGradientWanted
open scoped InnerProductSpace

/-- Parameters whose second species has resource `A₂` and interaction coefficient `a₂`, all
other rates and coefficients being `1` (with `δᵢ = 1 / 2`, `εᵢ = 0` and no hazard). -/
private noncomputable def params (A₂ a₂ : ℝ) : Parameters where
  r _ := 1
  δ _ := 1 / 2
  ε _ := 0
  A := ![fun _ => 1, fun _ => A₂]
  d _ _ := 0
  a := ![1, a₂]
  b _ := 1

-- The fecundity of the first species is `1 - u₁ - u₂`.
example (A₂ a₂ : ℝ) (u : Fin 2 → ℝ → Plane → ℝ) (t : ℝ) (x : Plane) :
    fecundity (params A₂ a₂) u 0 t x = 1 - u 0 t x - u 1 t x := by
  simp [fecundity, params]

-- The parameters are admissible on any domain.
example (Ω : Set Plane) (A₂ a₂ : ℝ) (hA : 0 ≤ A₂) : AdmissibleParameters Ω (params A₂ a₂) := by
  refine ⟨fun i => ⟨by simp [params], by simp [params], by norm_num [params], by simp [params]⟩,
    fun i x _ => ⟨?_, by simp [params]⟩, by simp [params], by simp [params]⟩
  fin_cases i
  · simp [params]
  · simpa [params] using hA

-- With `A₂ > 0` and `a₂ > 0` the species compete.
example : HasInteractionType Set.univ (params 1 1) .competition :=
  ⟨fun _ _ => by simp [params], by simp [params], by simp [params], by simp [params],
    fun _ _ => by simp [params], by simp [params]⟩

-- With `A₂ > 0` and `a₂ < 0` the second species is an intraguild predator.
example : HasInteractionType Set.univ (params 1 (-1)) .intraguildPredation :=
  ⟨fun _ _ => by simp [params], by simp [params], by simp [params], by simp [params],
    fun _ _ => by simp [params], by simp [params]⟩

-- With `A₂ = 0` and `a₂ < 0` the second species is a predator of the first.
example : HasInteractionType Set.univ (params 0 (-1)) .predatorPrey :=
  ⟨fun _ _ => by simp [params], by simp [params], by simp [params], by simp [params],
    fun _ _ => by simp [params], by simp [params]⟩

-- Competing species are not predator and prey.
example : ¬ HasInteractionType Set.univ (params 1 1) .predatorPrey := fun h => by
  have := h.2.2.2.2.2
  norm_num [params] at this

-- An intraguild predator does not compete.
example : ¬ HasInteractionType Set.univ (params 1 (-1)) .competition := fun h => by
  have := h.2.2.2.2.2
  norm_num [params] at this

-- A predator without resource is not an intraguild predator.
example : ¬ HasInteractionType Set.univ (params 0 (-1)) .intraguildPredation := fun h => by
  have := h.2.2.2.2.1 0 (Set.mem_univ _)
  simp [params] at this

section Model

variable (Ω : Set Plane) (n : Plane → Plane) (p : Parameters)
  (u φ : Fin 2 → ℝ → Plane → ℝ) (w : Fin 2 → ℝ → Plane → Plane)
  (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
  (hn : HasOutwardNormal Ω n)
  (hp : AdmissibleParameters Ω p)
  (hu : ∀ i t x, 0 < t → x ∈ closure Ω → 0 ≤ u i t x)
  (hregularity : ∀ i t x, 0 < t → x ∈ closure Ω →
    ContDiffAt ℝ 2 (u i t) x ∧ ContDiffAt ℝ 2 (φ i t) x)
  (hvelocity : ∀ i t x, 0 < t → x ∈ closure Ω →
    HasGradientAt (φ i t) (w i t x) x)
  (hpopulation : ∀ i t x, 0 < t → x ∈ Ω →
    HasDerivAt (fun s => u i s x)
      (p.r i * u i t x * fecundity p u i t x +
        p.δ i * Laplacian.laplacian (u i t) x -
        divergence ℝ (fun y => u i t y • w i t y) x) t)
  (hsmoothing : ∀ i t x, 0 < t → x ∈ Ω →
    -p.ε i * Laplacian.laplacian (φ i t) x + φ i t x = fecundity p u i t x)
  (hneumann : ∀ i t x, 0 < t → x ∈ frontier Ω →
    ⟪n x, gradient (u i t) x⟫_ℝ = 0 ∧ ⟪n x, gradient (φ i t) x⟫_ℝ = 0)
include hΩ hn hp hu hregularity hvelocity hpopulation hsmoothing hneumann

-- Under the balance hypotheses, only reproduction changes the total population of a species.
example (σ : Measure Plane) (i : Fin 2) (t : ℝ) (ht : 0 < t)
    (hB : BalanceHypotheses Ω n σ p u w i t) :
    HasDerivAt (fun s => ∫ x in Ω, u i s x)
      (∫ x in Ω, p.r i * u i t x * fecundity p u i t x) t :=
  (grindrodFitnessGradientDispersal Ω n p u φ w hΩ hn hp hu hregularity hvelocity hpopulation
    hsmoothing hneumann).2.2.2.1 σ i t ht hB

-- No individual crosses the boundary.
example (i : Fin 2) (t : ℝ) (ht : 0 < t) (x : Plane) (hx : x ∈ frontier Ω) :
    ⟪n x, flux p u w i t x⟫_ℝ = 0 :=
  (grindrodFitnessGradientDispersal Ω n p u φ w hΩ hn hp hu hregularity hvelocity hpopulation
    hsmoothing hneumann).2.2.1 i t x ht hx

-- Without smoothing, individuals move up the gradient of their fecundity.
example (i : Fin 2) (t : ℝ) (ht : 0 < t) (x : Plane) (hx : x ∈ Ω) (hε : p.ε i = 0) :
    w i t x = gradient (fecundity p u i t) x :=
  ((grindrodFitnessGradientDispersal Ω n p u φ w hΩ hn hp hu hregularity hvelocity hpopulation
    hsmoothing hneumann).2.1 i t x ht hx hε).2.2

end Model

end DomainsTest.Biology.Ecology.GrindrodFitnessGradient
