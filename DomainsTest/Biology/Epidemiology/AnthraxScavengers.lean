/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.AnthraxScavengers

/-! Tests for the zebra–carcass–scavenger anthrax model. -/

namespace AnthraxScavengersTest

open Domains.Biology.Epidemiology.AnthraxScavengers

/-- The zebra coordinate of the field is `r z (1 - z / K) - μ z - a c z`. -/
example (P : Params) (x : State) :
    field P x 0 = P.r * x 0 * (1 - x 0 / P.K) - P.μ * x 0 - P.a * x 2 * x 0 := by
  simp [field]

/-- The natural-death-carcass coordinate of the field is `μ z - ρ u - α j u`. -/
example (P : Params) (x : State) : field P x 1 = P.μ * x 0 - P.ρ * x 1 - P.α * x 3 * x 1 := by
  simp [field]

/-- The anthrax-carcass coordinate of the field is `a c z - ρ c - α j c`. -/
example (P : Params) (x : State) :
    field P x 2 = P.a * x 2 * x 0 - P.ρ * x 2 - P.α * x 3 * x 2 := by
  simp [field]

/-- The scavenger coordinate of the field is `b j (u + c) - d j`. -/
example (P : Params) (x : State) : field P x 3 = P.b * x 3 * (x 1 + x 2) - P.d * x 3 := by
  simp [field]

/-- `E₁` has neither anthrax carcasses nor scavengers. -/
example (P : Params) : E1 P 2 = 0 ∧ E1 P 3 = 0 := by
  simp [E1]

/-- `E₂` has no anthrax carcasses and `d / b` natural-death carcasses. -/
example (P : Params) : E2 P 1 = P.d / P.b ∧ E2 P 2 = 0 := by
  simp [E2]

/-- `E₃` has no scavengers, and its zebra coordinate is `ρ / a`. -/
example (P : Params) : E3 P 0 = P.ρ / P.a ∧ E3 P 3 = 0 := by
  simp [E3]

/-- `E₄` has `μ / a` natural-death carcasses and `d / b - μ / a` anthrax carcasses. -/
example (P : Params) : E4 P 1 = P.μ / P.a ∧ E4 P 2 = P.d / P.b - P.μ / P.a := by
  simp [E4]

/-- `D(E₁) = b μ K (1 - m) / (ρ d)` and `D(E₃) = (b r / (a d)) (1 - ρ / (a K))`. -/
example (P : Params) : DE1 P = P.b * P.μ * P.K * (1 - P.μ / P.r) / (P.ρ * P.d) ∧
    DE3 P = P.b * P.r / (P.a * P.d) * (1 - P.ρ / (P.a * P.K)) :=
  ⟨rfl, rfl⟩

/-- `R_J = a d / (b μ)` does not involve the scavengers' feeding rate `α`. -/
example (P : Params) (α' : ℝ) : RJ { P with α := α' } = RJ P :=
  rfl

/-- For `r = K = μ = a = ρ = α = b = d = 1`: `m = 1`, `R_Z = 0` and `R_J = 1`. -/
example : m ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ = 1 ∧ RZ ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ = 0 ∧
    RJ ⟨1, 1, 1, 1, 1, 1, 1, 1⟩ = 1 := by
  norm_num [m, RZ, RJ]

end AnthraxScavengersTest
