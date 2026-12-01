/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The Reynolds equation from the lubrication approximation -/

open Set MeasureTheory
open scoped ContDiff

namespace WantedExt.Physics

/-- Let `L > 0`, let `h` be a smooth positive function on `[0, L]`, let `μ > 0` and `U : ℝ`, and let
`P` be twice continuously differentiable on `[0, L]`, with derivatives taken within `[0, L]`
(`P'` is `derivWithin P (Icc 0 L)`). In the lubrication approximation of a thin gap `0 < Y < h x`
whose lower wall moves with speed `U` and whose upper wall is at rest, the velocity `u x Y` in each
cross-section is a solution `w` of the two-point problem `μ * w'' Y = P' x` for `0 < Y < h x`,
`w 0 = U`, `w (h x) = 0`, with `w` twice continuously differentiable on `[0, h x]`. Then:

1. for each `x ∈ [0, L]` this problem has exactly one solution, the Couette–Poiseuille profile
   `u x Y = P' x / (2 * μ) * (Y ^ 2 - Y * h x) + U * (1 - Y / h x)`;
2. its flux `q x = ∫ Y in 0..h x, u x Y` equals `-(h x) ^ 3 / (12 * μ) * P' x + U * h x / 2`;
3. `q` is constant on `[0, L]` if and only if `P` solves the Reynolds equation
   `d/dx ((h x) ^ 3 * P' x) = 6 * μ * U * h' x` on `[0, L]`;
4. for given end pressures `P₀` and `P_L` the Reynolds equation has a twice continuously
   differentiable solution `P` with `P 0 = P₀` and `P L = P_L`, unique on `[0, L]` (values of `P`
   outside `[0, L]` play no role), and every such solution has
   `P' x = 6 * μ * U / (h x) ^ 2 - 12 * μ * q / (h x) ^ 3` for a constant `q` determined by
   `P_L - P₀ = ∫ x in 0..L, (6 * μ * U * (h x)⁻¹ ^ 2 - 12 * μ * q * (h x)⁻¹ ^ 3)`.

Source: R. L. Panton, *Incompressible Flow*, 4th edition, Wiley (2013), for the lubrication
approximation. -/
public theorem_wanted reynolds_lubrication {L μ U : ℝ} (hL : 0 < L) (hμ : 0 < μ) (h : ℝ → ℝ)
    (hh : ContDiffOn ℝ ∞ h (Icc 0 L)) (hpos : ∀ x ∈ Icc 0 L, 0 < h x) :
    let prof : ℝ → ℝ → ℝ → ℝ := fun P' x Y => P' / (2 * μ) * (Y ^ 2 - Y * h x) + U * (1 - Y / h x)
    let BVP : ℝ → ℝ → (ℝ → ℝ) → Prop := fun P' x w =>
      ContDiffOn ℝ 2 w (Icc 0 (h x)) ∧
        (∀ Y ∈ Ioo 0 (h x), μ * deriv (deriv w) Y = P') ∧ w 0 = U ∧ w (h x) = 0
    (∀ (P : ℝ → ℝ), ContDiffOn ℝ 2 P (Icc 0 L) → ∀ x ∈ Icc 0 L,
      BVP (derivWithin P (Icc 0 L) x) x (prof (derivWithin P (Icc 0 L) x) x) ∧
        ∀ w, BVP (derivWithin P (Icc 0 L) x) x w → ∀ Y ∈ Icc 0 (h x),
          w Y = prof (derivWithin P (Icc 0 L) x) x Y) ∧
    (∀ (P : ℝ → ℝ), ContDiffOn ℝ 2 P (Icc 0 L) → ∀ x ∈ Icc 0 L,
      ∫ Y in (0 : ℝ)..h x, prof (derivWithin P (Icc 0 L) x) x Y =
        -(h x) ^ 3 / (12 * μ) * derivWithin P (Icc 0 L) x + U * h x / 2) ∧
    (∀ (P : ℝ → ℝ), ContDiffOn ℝ 2 P (Icc 0 L) →
      ((∀ x ∈ Icc 0 L, ∫ Y in (0 : ℝ)..h x, prof (derivWithin P (Icc 0 L) x) x Y =
          ∫ Y in (0 : ℝ)..h 0, prof (derivWithin P (Icc 0 L) 0) 0 Y) ↔
        ∀ x ∈ Icc 0 L, derivWithin (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s) (Icc 0 L) x =
          6 * μ * U * derivWithin h (Icc 0 L) x)) ∧
    ∀ P₀ P_L : ℝ,
      let Sol : (ℝ → ℝ) → Prop := fun P => ContDiffOn ℝ 2 P (Icc 0 L) ∧ P 0 = P₀ ∧ P L = P_L ∧
        ∀ x ∈ Icc 0 L, derivWithin (fun s => h s ^ 3 * derivWithin P (Icc 0 L) s) (Icc 0 L) x =
          6 * μ * U * derivWithin h (Icc 0 L) x
      (∃ P, Sol P) ∧ (∀ P P', Sol P → Sol P' → EqOn P P' (Icc 0 L)) ∧ ∀ P, Sol P → ∃ q : ℝ,
        (∀ x ∈ Icc 0 L, derivWithin P (Icc 0 L) x = 6 * μ * U / h x ^ 2 - 12 * μ * q / h x ^ 3) ∧
        P_L - P₀ = ∫ x in (0 : ℝ)..L, (6 * μ * U * (h x)⁻¹ ^ 2 - 12 * μ * q * (h x)⁻¹ ^ 3)

end WantedExt.Physics
