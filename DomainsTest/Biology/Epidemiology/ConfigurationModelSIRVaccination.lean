/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.ConfigurationModelSIRVaccination

namespace DomainsTest.Biology.Epidemiology.ConfigurationModelSIRVaccination

open Domains.Biology.Epidemiology.ConfigurationModelSIRVaccination

/-- `g` sums `μ^S₀(k) α^k θ^{ξ(k)}` over the degrees. -/
example (mu0 xi : ℕ → ℝ) (α θ : ℝ) :
    g mu0 xi α θ = ∑' k : ℕ, mu0 k * α ^ k * θ ^ (xi k) :=
  rfl

/-- On the degree measure carried by the nodes of degree one, `g(α, θ) = c α θ^{ξ(1)}`. -/
example (c α θ : ℝ) (xi : ℕ → ℝ) :
    g (fun k => if k = 1 then c else 0) xi α θ = c * α * θ ^ (xi 1) := by
  rw [g, tsum_eq_single 1 (by intro b hb; simp [hb])]
  simp

/-- Without vaccination (`ξ = 0`), `g` is the generating function of the initial degree
measure. -/
example (mu0 : ℕ → ℝ) (α θ : ℝ) : g mu0 (fun _ => 0) α θ = psi mu0 α := by
  simp [g, psi]

/-- Without vaccination (`ξ = 0`), `∂_α g` is the derivative of the generating function. -/
example (mu0 : ℕ → ℝ) (α θ : ℝ) : gAlpha mu0 (fun _ => 0) α θ = psiDeriv mu0 α := by
  simp [gAlpha, psiDeriv]

/-- Without vaccination (`ξ = 0`), `∂_αα g` is the second derivative of the generating
function. -/
example (mu0 : ℕ → ℝ) (α θ : ℝ) :
    gAlphaAlpha mu0 (fun _ => 0) α θ = psiSecondDeriv mu0 α := by
  simp [gAlphaAlpha, psiSecondDeriv]

/-- Without vaccination (`ξ = 0`), `∂_θ g` vanishes and so does the vaccination coefficient. -/
example (mu0 : ℕ → ℝ) (α θ : ℝ) :
    gTheta mu0 (fun _ => 0) α θ = 0 ∧ coeffTheta mu0 (fun _ => 0) α θ = 0 := by
  constructor
  · simp [gTheta]
  · simp [coeffTheta, gAlphaTheta]

/-- The infection coefficient is `α ∂_αα g / ∂_α g`, and Lean's `x / 0 = 0` makes it `0` where
`∂_α g` vanishes. -/
example (mu0 xi : ℕ → ℝ) (α θ : ℝ) (h : gAlpha mu0 xi α θ = 0) :
    coeffAlpha mu0 xi α θ = 0 := by
  simp [coeffAlpha, h]

/-- A control admissible for `ν` is measurable and takes values in `[0, ν]`. -/
example (ν : ℝ) (π : ℝ → ℝ) (h : IsAdmissible ν π) (t : ℝ) : 0 ≤ π t ∧ π t ≤ ν :=
  ⟨(h.mem t).1, (h.mem t).2⟩

/-- The constant control `0` is admissible for every `ν ≥ 0`. -/
example (ν : ℝ) (hν : 0 ≤ ν) : IsAdmissible ν (fun _ => 0) where
  measurable := measurable_const
  mem := fun _ => ⟨le_refl 0, hν⟩

end DomainsTest.Biology.Epidemiology.ConfigurationModelSIRVaccination
