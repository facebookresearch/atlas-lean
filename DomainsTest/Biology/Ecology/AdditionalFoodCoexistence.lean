/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AdditionalFoodCoexistence

/-! Tests for coexistence in the additional-food predator–pest model. With `γ = 3`, `β = 1`,
`δ = 3/4`, `α = ξ = 1`, `δ̂ = 1/4`, the coexistence equilibrium is `(2, 4/3)`, the threshold is
`10/3`, and the equilibrium is locally exponentially stable although `γ` exceeds the classical
bound `1 + α ξ = 2`; the reduction to the Rosenzweig–MacArthur model applies, with break-even
density `2` and coexistence equilibrium `(2, 4/3)`, and the two vector fields differ at pest
density `-(1 + α ξ) = -2`; the equilibrium is globally asymptotically stable. With `γ = 1`,
`β = 1`, `δ = 1/2`, `α = 0` and `ξ = 1/4`, `δ̂ = 1/4`, the coexistence equilibrium is `(1/2, 3/4)`,
the threshold is `5/3`, `γ` is not below the classical bound `1 + α ξ = 1`, and every solution with
positive initial densities converges to the equilibrium. With `ξ = 0` the hypotheses `δ̂ > 0` and a
positive equilibrium can hold while `δ̂ = δ`, so `δ > δ̂` needs `ξ > 0`. Some parameters have a
positive equilibrium with `δ̂ < 0`. -/

@[expose] public section

namespace DomainsTest.Biology.Ecology.AdditionalFoodCoexistence

open Domains.Biology.Ecology.AdditionalFoodPredatorPest
open Domains.Biology.Ecology.AdditionalFoodCoexistence
open MathlibExt.Analysis.ODE
open Filter Topology

/-- The parameters `γ = 3`, `β = 1`, `δ = 3/4`, `α = 1` and `ξ = 1`. -/
noncomputable def ex : Params :=
  ⟨3, 1, 3 / 4, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem ex_effectiveDeath : effectiveDeath ex = 1 / 4 := by
  norm_num [effectiveDeath, ex]

private theorem ex_field : ex.field (2, 4 / 3) = 0 := by
  norm_num [Params.field, ex]

-- `(2, 4/3)` is the only positive equilibrium.
private theorem ex_coexistence : coexistencePest ex = 2 ∧ coexistencePredator ex = 4 / 3 := by
  have h := positiveEquilibrium.2.2 (by rw [ex_effectiveDeath]; norm_num) 2 (4 / 3) (by norm_num)
    (by norm_num) ex_field
  exact ⟨h.1.symm, h.2.symm⟩

-- The threshold is `10/3`, so `γ = 3` satisfies it but not the classical bound `γ < 1 + α ξ = 2`.
example : ex.γ < (1 + ex.α * ex.ξ) * (ex.β + effectiveDeath ex) / (ex.β - effectiveDeath ex) ∧
    ¬ ex.γ < 1 + ex.α * ex.ξ := by
  rw [ex_effectiveDeath]
  norm_num [ex]

-- So `(2, 4/3)` is locally exponentially stable and Lyapunov stable.
example : IsLocallyExponentiallyStable ex.field (2, 4 / 3) ∧
    IsLyapunovStable ex.field (2, 4 / 3) := by
  have h := (coexistence_isLocallyExponentiallyStable (p := ex)
    (by rw [ex_effectiveDeath]; norm_num) (by norm_num) (by norm_num) ex_field).2
    (by rw [ex_effectiveDeath]; norm_num [ex])
  exact ⟨h.2.1, h.2.2⟩

-- The reduction to the Rosenzweig–MacArthur model applies: `δ̂ = 1/4 > 0`, `δ < β` and
-- `x* = 2 < γ = 3 ≤ 1 + α ξ + 2 x* = 6`; the break-even density of that model is `2` and its
-- coexistence equilibrium is `(2, 4/3)`.
example (h₁ : ex.δ < ex.β) (h₂ : 0 < effectiveDeath ex) :
    (rmParams ex h₁ h₂).lam = 2 ∧ (rmParams ex h₁ h₂).coexistenceEq = (2, 4 / 3) := by
  obtain ⟨hx, hy⟩ := ex_coexistence
  have h := rosenzweigMacArthur_reduction h₂ h₁ (by rw [hx]; norm_num [ex])
    (by rw [hx]; norm_num [ex])
  obtain ⟨-, -, -, -, hcoex, -⟩ := h
  rw [hx, hy] at hcoex
  exact ⟨congrArg Prod.fst hcoex, hcoex⟩

-- At pest density `-(1 + α ξ) = -2`, where both models read their quotients as `0`, the two vector
-- fields differ: at `(-2, 1)` the predator components are `-δ̂ = -1/4` and `-δ = -3/4`.
example (h₁ : ex.δ < ex.β) (h₂ : 0 < effectiveDeath ex) :
    (rmParams ex h₁ h₂).field (-2, 1) ≠ ex.field (-2, 1) := by
  intro h
  have h2 := congrArg Prod.snd h
  simp only [Domains.Biology.Ecology.RosenzweigMacArthur.Params.field, rmParams,
    ex_effectiveDeath] at h2
  norm_num [Params.field, ex] at h2

-- `(2, 4/3)` is globally asymptotically stable: it is Lyapunov stable, and every solution with
-- positive initial densities converges to it.
example : IsLyapunovStable ex.field (2, 4 / 3) ∧
    ∀ z : ℝ → ℝ × ℝ, ex.IsSolution z → 0 < (z 0).1 → 0 < (z 0).2 →
      Tendsto z atTop (𝓝 (2, 4 / 3)) :=
  coexistence_globallyAsymptoticallyStable ex (by rw [ex_effectiveDeath]; norm_num)
    (by norm_num) (by norm_num) ex_field (by rw [ex_effectiveDeath]; norm_num [ex])

/-- The parameters `γ = 1`, `β = 1`, `δ = 1/2`, `α = 0` and `ξ = 1/4`. -/
noncomputable def zeroHandling : Params :=
  ⟨1, 1, 1 / 2, 0, 1 / 4, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num⟩

private theorem zeroHandling_effectiveDeath : effectiveDeath zeroHandling = 1 / 4 := by
  norm_num [effectiveDeath, zeroHandling]

private theorem zeroHandling_field : zeroHandling.field (1 / 2, 3 / 4) = 0 := by
  norm_num [Params.field, zeroHandling]

-- With `α = 0`, the threshold is `5/3`, while `γ = 1` is not below the classical bound
-- `1 + α ξ = 1`.
example : zeroHandling.γ < (1 + zeroHandling.α * zeroHandling.ξ) *
      (zeroHandling.β + effectiveDeath zeroHandling) /
        (zeroHandling.β - effectiveDeath zeroHandling) ∧
    ¬ zeroHandling.γ < 1 + zeroHandling.α * zeroHandling.ξ := by
  rw [zeroHandling_effectiveDeath]
  norm_num [zeroHandling]

-- Every solution with positive initial densities converges to `(1/2, 3/4)`.
example (z : ℝ → ℝ × ℝ) (hz : zeroHandling.IsSolution z) (h₁ : 0 < (z 0).1)
    (h₂ : 0 < (z 0).2) : Tendsto z atTop (𝓝 (1 / 2, 3 / 4)) :=
  (coexistence_globallyAsymptoticallyStable zeroHandling
    (by rw [zeroHandling_effectiveDeath]; norm_num) (by norm_num) (by norm_num) zeroHandling_field
    (by rw [zeroHandling_effectiveDeath]; norm_num [zeroHandling])).2 z hz h₁ h₂

/-- The parameters `γ = 3`, `β = 1`, `δ = 1/2`, `α = 1` and `ξ = 0`, without additional food. -/
noncomputable def noFood : Params :=
  ⟨3, 1, 1 / 2, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, le_rfl⟩

-- Here `δ̂ = δ = 1/2 > 0` and `(1, 4/3)` is a positive equilibrium, yet `δ > δ̂` fails.
example : 0 < effectiveDeath noFood ∧ noFood.field (1, 4 / 3) = 0 ∧
    ¬ effectiveDeath noFood < noFood.δ := by
  norm_num [effectiveDeath, Params.field, noFood]

-- A positive equilibrium with `δ̂ < 0`.
example : ∃ p : Params, (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ p.field (x, y) = 0) ∧
    effectiveDeath p < 0 := by
  let p : Params :=
    ⟨10, 1 / 2, 1, 1 / 10, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨h1, h2⟩ := coexistence_forces.2 p rfl rfl rfl rfl rfl
  exact ⟨p, ⟨6, 16 / 5, by norm_num, by norm_num, h1⟩, by rw [h2]; norm_num⟩

end DomainsTest.Biology.Ecology.AdditionalFoodCoexistence
