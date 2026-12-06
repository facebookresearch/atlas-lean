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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Single-locus clines with dominance in a step environment -/

@[expose] public section

namespace WantedExt.Biology.SingleLocusDominanceWanted

open Filter
open scoped Topology

/-- A cline is globally `C¹`; the ODE holds on the two open half-lines. -/
def IsCline (lam αPlus αMinus h : ℝ) (P : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 P ∧
    (∀ x, P x ∈ Set.Ioo 0 1) ∧
    (∀ x, x ≠ 0 →
      HasDerivAt (deriv P)
        (-lam * (if 0 ≤ x then αPlus else -αMinus) *
          P x * (1 - P x) * (1 + h - 2 * h * P x)) x) ∧
    Tendsto P atBot (𝓝 0) ∧ Tendsto P atTop (𝓝 1) ∧
    Tendsto (deriv P) atBot (𝓝 0) ∧ Tendsto (deriv P) atTop (𝓝 0)

def phi (y h : ℝ) : ℝ := 3 - 2 * y + 3 * h * (1 - y) ^ 2

/-- The positive-side integration constant, including complete dominance. -/
noncomputable def fPlus (y h : ℝ) : ℝ :=
  if h = 1 then
    Real.sqrt 3 * Real.sqrt (1 + 3 * y) / (2 * Real.sqrt (1 - y))
  else
    (2 + (1 - 3 * h) * y +
      Real.sqrt 3 * Real.sqrt (1 - h) * Real.sqrt (phi (1 - y) (-h))) / (1 - y)

/-- The negative-side integration constant, including complete dominance. -/
noncomputable def fMinus (y h : ℝ) : ℝ :=
  if h = -1 then fPlus (1 - y) 1 else (fPlus (1 - y) (-h))⁻¹

noncomputable def zPlus (lam αPlus h a0 x : ℝ) : ℝ :=
  fPlus a0 h * Real.exp (x * Real.sqrt (lam * αPlus) * Real.sqrt (1 - h))

noncomputable def zMinus (lam αMinus h a0 x : ℝ) : ℝ :=
  fMinus a0 h * Real.exp (x * Real.sqrt (lam * αMinus) * Real.sqrt (1 + h))

/-- Positive selection magnitudes and intensity, with spatially constant dominance in
`[-1, 1]`, have a unique single-locus cline in a step environment. Its matching frequency
is the unique root in `(0, 1)` of the stated quartic, and all four explicit branches hold.
The center slope is independent of dominance, is maximal at equal selection magnitudes
for fixed total magnitude and intensity, and tends to zero as either magnitude tends to
zero from above while the other tends to that fixed total. The ODE is imposed away from
zero: the cline and its first derivative are continuous across the step, while its second
derivative has a jump there.
The endpoint integration constants follow Equation (3.6).

Source: Reinhard Bürger, "Two-locus clines on the real line with a step environment",
Theoretical Population Biology 117 (2017), 1–22, https://doi.org/10.1016/j.tpb.2017.08.002.
Preprint: https://doi.org/10.48550/arXiv.1708.03499, Section 3, Theorem 3.2,
Equations (3.6), (3.8), (3.10), (3.16), (3.26), and Corollary 3.3(i–ii). -/
public theorem_wanted singleLocusCline (lam αPlus αMinus h : ℝ)
    (hlam : 0 < lam) (hPlus : 0 < αPlus) (hMinus : 0 < αMinus)
    (hLower : -1 ≤ h) (hUpper : h ≤ 1) :
    ∃ (P : ℝ → ℝ) (a0 : ℝ),
      IsCline lam αPlus αMinus h P ∧
      (∀ Q : ℝ → ℝ, IsCline lam αPlus αMinus h Q → Q = P) ∧
      a0 ∈ Set.Ioo 0 1 ∧
      a0 ^ 2 * phi a0 h = αPlus / (αPlus + αMinus) ∧
      (∀ b : ℝ, b ∈ Set.Ioo 0 1 →
        b ^ 2 * phi b h = αPlus / (αPlus + αMinus) → b = a0) ∧
      (∀ x : ℝ, 0 ≤ x → h < 1 →
        P x = 1 - 6 * (1 - h) /
          (zPlus lam αPlus h a0 x + 2 * (1 - 3 * h) +
            (1 + 3 * h) * (zPlus lam αPlus h a0 x)⁻¹)) ∧
      (∀ x : ℝ, x < 0 → -1 < h →
        P x = 6 * (1 + h) /
          ((1 - 3 * h) * zMinus lam αMinus h a0 x + 2 * (1 + 3 * h) +
            (zMinus lam αMinus h a0 x)⁻¹)) ∧
      (∀ x : ℝ, 0 ≤ x → h = 1 →
        P x = 1 - 12 / (9 + 4 * (x * Real.sqrt (lam * αPlus) + fPlus a0 h) ^ 2)) ∧
      (∀ x : ℝ, x < 0 → h = -1 →
        P x = 12 / (9 + 4 * (x * Real.sqrt (lam * αMinus) - fMinus a0 h) ^ 2)) ∧
      P 0 = a0 ∧
      HasDerivAt P
        (Real.sqrt (lam / 3) * Real.sqrt (αPlus * αMinus / (αPlus + αMinus))) 0 ∧
      (∀ k : ℝ, -1 ≤ k → k ≤ 1 → ∀ Q : ℝ → ℝ,
        IsCline lam αPlus αMinus k Q → deriv Q 0 = deriv P 0) ∧
      (∀ Q : ℝ → ℝ,
        IsCline lam ((αPlus + αMinus) / 2) ((αPlus + αMinus) / 2) h Q →
          deriv P 0 ≤ deriv Q 0) ∧
      (∀ Q : ℝ → ℝ → ℝ,
        (∀ t : ℝ, 0 < t → t < αPlus + αMinus →
          IsCline lam t (αPlus + αMinus - t) h (Q t)) →
          Tendsto (fun t => deriv (Q t) 0) (𝓝[Set.Ioi 0] 0) (𝓝 0)) ∧
      (∀ Q : ℝ → ℝ → ℝ,
        (∀ t : ℝ, 0 < t → t < αPlus + αMinus →
          IsCline lam (αPlus + αMinus - t) t h (Q t)) →
          Tendsto (fun t => deriv (Q t) 0) (𝓝[Set.Ioi 0] 0) (𝓝 0))

end WantedExt.Biology.SingleLocusDominanceWanted
