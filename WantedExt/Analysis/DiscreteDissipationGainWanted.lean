/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Control.DiscreteDissipationGain

namespace ControlTheory.StateSpaceCoeffs

open Matrix WithLp
open scoped BigOperators lp ENNReal

local notation "F" => Fin 1
local notation "H" => (Matrix.of (fun (_ _ : F) => (1 / 2 : ℝ)))
local notation "I₁" => (1 : Matrix F F ℝ)
local notation "M₂" => dissipationMatrix H I₁ I₁ 0 2 2
local notation "energy " v:max => ∑' k, ‖toLp 2 (v k)‖ ^ 2

/-- **Discrete-time dissipation and an ℓ² gain certificate.** For finite real state-space
matrices, positive semidefinite storage `P` (including symmetry) and `γ ≥ 0`, a nonpositive
`dissipationMatrix` gives the finite-horizon inequality with both storage endpoints, the
zero-state energy bound, and the gain bound for every square-summable input. Norms on each
coordinate space are Euclidean. For `halfPoleSystem`, storage `2x²` certifies gain `2`;
this is the supremum of finite-energy gain ratios and the maximum transfer modulus on the
unit circle, attained at `z = 1`. No converse or internal stability is asserted.

Source: Boyd, El Ghaoui, Feron and Balakrishnan, *Linear Matrix Inequalities in System and
Control Theory*, SIAM, 1994, §2.7.3,
for the continuous-time analogue. The discrete-time semidefinite sufficiency statement and
scalar example follow from the storage difference. The formulation reuses the proved
`discrete_time_dissipation_gain_certificate`. -/
theorem_wanted dissipation_and_gain_certificate :
    (∀ {n m p : Type} [Fintype n] [Fintype m] [Fintype p] [DecidableEq m]
        {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {D : Matrix p m ℝ}
        {P : Matrix n n ℝ} {γ : ℝ},
      P.PosSemidef → 0 ≤ γ → (-(dissipationMatrix A B C D P γ)).PosSemidef →
      let s := ofMatrix A B C D
      (∀ (u : ℕ → m → ℝ) (x₀ : n → ℝ) (N : ℕ),
        ∑ k ∈ Finset.range N, ‖toLp 2 (s.dtOutput u x₀ k)‖ ^ 2 ≤
          γ ^ 2 * ∑ k ∈ Finset.range N, ‖toLp 2 (u k)‖ ^ 2 + x₀ ⬝ᵥ (P *ᵥ x₀) -
            s.dtTraj u x₀ N ⬝ᵥ (P *ᵥ s.dtTraj u x₀ N)) ∧
      (∀ (u : ℕ → m → ℝ) (N : ℕ),
        ∑ k ∈ Finset.range N, ‖toLp 2 (s.dtOutput u 0 k)‖ ^ 2 ≤
          γ ^ 2 * ∑ k ∈ Finset.range N, ‖toLp 2 (u k)‖ ^ 2) ∧
      (∀ (u : ℕ → m → ℝ), Summable (fun k => ‖toLp 2 (u k)‖ ^ 2) →
        Summable (fun k => ‖toLp 2 (s.dtOutput u 0 k)‖ ^ 2) ∧
          Real.sqrt (energy (s.dtOutput u 0)) ≤ γ * Real.sqrt (energy u)) ∧
      (∀ u : ℓ²(ℕ, EuclideanSpace ℝ m), ∃ y : ℓ²(ℕ, EuclideanSpace ℝ p),
        (∀ k, ofLp (y k) = s.dtOutput (fun j => ofLp (u j)) 0 k) ∧ ‖y‖ ≤ γ * ‖u‖)) ∧
    M₂ = fromBlocks (-H) I₁ I₁ (-2) ∧ (-M₂).PosSemidef ∧
    IsLUB {r : ℝ | ∃ u : ℕ → F → ℝ, Summable (fun k => ‖toLp 2 (u k)‖ ^ 2) ∧
      0 < energy u ∧ r = Real.sqrt (energy (halfPoleSystem.dtOutput u 0)) /
        Real.sqrt (energy u)} 2 ∧
    ‖((1 : ℂ) - 1 / 2)⁻¹‖ = 2 ∧
    IsGreatest {r : ℝ | ∃ z : ℂ, ‖z‖ = 1 ∧ r = ‖(z - 1 / 2)⁻¹‖} 2

end ControlTheory.StateSpaceCoeffs
