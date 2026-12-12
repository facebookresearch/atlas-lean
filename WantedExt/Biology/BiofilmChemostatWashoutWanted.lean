/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Washout and clogging in a chemostat with biofilm-driven dilution

In a chemostat whose wall biofilm `w` occupies volume, the fluid volume shrinks and the dilution
rate becomes `D(w) = D₀ w₀ / (w₀ - w)`, with `w₀` the biofilm capacity, so `D(w) → ∞` as
`w ↑ w₀`. In dimensionless form, with nutrient `S`, planktonic biomass `u`, wall biomass `w`,
uptake functions `f, g` (`C¹`, increasing, `f 0 = g 0 = 0`), adhesion rate `α` and sloughing
rate `β`, the model is `S' = D(w)(1 - S) - f(S) u - g(S) w`,
`u' = (f(S) - D(w)) u - α u + β w`, `w' = (g(S) - β) w + α u` with `D(w) = w₀ / (w₀ - w)`
(`originalField`). Multiplying the vector field by `1 - w / w₀` gives the rescaled system
(`field`) on `Ω = {0 ≤ S ≤ 1, u ≥ 0, 0 ≤ w ≤ w₀}` (`Omega`). Stability notions are relative to
`Ω` and conditional on forward integral curves; the instability clause asserts a finite solution
segment in `Ω` that leaves a neighbourhood. The page's remark that the rescaled system is well
posed (Theorem 2.1) is stated only as the forward invariance of `Ω` for given integral curves, not
as an existence theorem.

Source: X. Duan and S. S. Pilyugin, "A Chemostat Model with Variable Dilution Rate Due to Biofilm
Growth", SIAM Journal on Applied Mathematics 85 (2025), 2295–2317,
<https://doi.org/10.1137/24m1704890>; numbering as in arXiv:2411.05213: Theorems 2.1, 3.1, 3.2 and
4.3 and Lemmas 4.1 and 4.2.
-/

@[expose] public section

namespace WantedExt.Biology.BiofilmChemostatWashoutWanted

open Filter Set Topology

/-- The data of the biofilm chemostat: the nutrient uptake functions `f` (planktonic) and `g`
(wall), the biofilm capacity `w₀`, the adhesion rate `α` and the sloughing rate `β`.

Source: Duan and Pilyugin (2025), Section 2, the dimensionless model,
<https://doi.org/10.1137/24m1704890>. -/
structure Params where
  /-- The uptake function `f` of the planktonic biomass. -/
  f : ℝ → ℝ
  /-- The uptake function `g` of the wall biomass. -/
  g : ℝ → ℝ
  /-- The biofilm capacity `w₀`. -/
  w₀ : ℝ
  /-- The adhesion rate `α`. -/
  α : ℝ
  /-- The sloughing rate `β`. -/
  β : ℝ

namespace Params

/-- The assumptions: `f, g` are `C¹`, increasing, with `f 0 = g 0 = 0`, and the capacity and the
adhesion and sloughing rates are positive.

Source: Duan and Pilyugin (2025), Section 2, assumptions on the uptake functions,
<https://doi.org/10.1137/24m1704890>. -/
structure Admissible (P : Params) : Prop where
  contDiff_f : ContDiff ℝ 1 P.f
  contDiff_g : ContDiff ℝ 1 P.g
  strictMono_f : StrictMono P.f
  strictMono_g : StrictMono P.g
  f_zero : P.f 0 = 0
  g_zero : P.g 0 = 0
  w₀_pos : 0 < P.w₀
  α_pos : 0 < P.α
  β_pos : 0 < P.β

/-- The dilution rate `D(w) = w₀ / (w₀ - w)` (dimensionless), which blows up as `w ↑ w₀`.

Source: Duan and Pilyugin (2025), Section 2, the dilution rate `D(w)`,
<https://doi.org/10.1137/24m1704890>. -/
noncomputable def dilution (P : Params) (w : ℝ) : ℝ := P.w₀ / (P.w₀ - w)

/-- The **original system** on the state `x = (S, u, w)` (`x 0 = S`, `x 1 = u`, `x 2 = w`):
`S' = D(w)(1 - S) - f(S) u - g(S) w`, `u' = (f(S) - D(w)) u - α u + β w`,
`w' = (g(S) - β) w + α u`.

Source: Duan and Pilyugin (2025), Section 2, the model, <https://doi.org/10.1137/24m1704890>. -/
noncomputable def originalField (P : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.dilution (x 2) * (1 - x 0) - P.f (x 0) * x 1 - P.g (x 0) * x 2,
    (P.f (x 0) - P.dilution (x 2)) * x 1 - P.α * x 1 + P.β * x 2,
    (P.g (x 0) - P.β) * x 2 + P.α * x 1]

/-- The **rescaled system**, the original field multiplied by `1 - w / w₀`:
`S' = 1 - S - (1 - w / w₀) [u f(S) + w g(S)]`,
`u' = -u + (1 - w / w₀) [(f(S) - α) u + β w]`,
`w' = (1 - w / w₀) [α u + (g(S) - β) w]`.

Source: Duan and Pilyugin (2025), Section 2, the rescaled system and Theorem 2.1,
<https://doi.org/10.1137/24m1704890>. -/
noncomputable def field (P : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![1 - x 0 - (1 - x 2 / P.w₀) * (x 1 * P.f (x 0) + x 2 * P.g (x 0)),
    -x 1 + (1 - x 2 / P.w₀) * ((P.f (x 0) - P.α) * x 1 + P.β * x 2),
    (1 - x 2 / P.w₀) * (P.α * x 1 + (P.g (x 0) - P.β) * x 2)]

/-- The state space `Ω = {0 ≤ S ≤ 1, u ≥ 0, 0 ≤ w ≤ w₀}`.

Source: Duan and Pilyugin (2025), Theorem 2.1, the set `Ω`, <https://doi.org/10.1137/24m1704890>. -/
def Omega (P : Params) : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ P.w₀}

/-- The interior of `Ω`: `0 < S < 1`, `u > 0`, `0 < w < w₀`.

Source: Duan and Pilyugin (2025), Theorems 3.2 and 4.3, solutions starting in the interior of `Ω`,
<https://doi.org/10.1137/24m1704890>. -/
def OmegaInterior (P : Params) : Set (Fin 3 → ℝ) :=
  {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ 0 < x 2 ∧ x 2 < P.w₀}

/-- The washout equilibrium `E₀ = (1, 0, 0)`.

Source: Duan and Pilyugin (2025), Section 3, the washout equilibrium `E₀`,
<https://doi.org/10.1137/24m1704890>. -/
def washout : Fin 3 → ℝ := ![1, 0, 0]

/-- The clogged state `E_w = (1, 0, w₀)`.

Source: Duan and Pilyugin (2025), Section 4, the clogged state `E_w`,
<https://doi.org/10.1137/24m1704890>. -/
def clogged (P : Params) : Fin 3 → ℝ := ![1, 0, P.w₀]

/-- `A = f(1) - 1 - α`.

Source: Duan and Pilyugin (2025), Theorem 3.1, <https://doi.org/10.1137/24m1704890>. -/
def A (P : Params) : ℝ := P.f 1 - 1 - P.α

/-- `B = g(1) - β`.

Source: Duan and Pilyugin (2025), Theorem 3.1, <https://doi.org/10.1137/24m1704890>. -/
def B (P : Params) : ℝ := P.g 1 - P.β

/-- An equilibrium `x` of the rescaled system is **locally exponentially stable** relative to `Ω`:
there are `r, C, κ > 0` such that forward integral curves starting in `Ω` within `r` of `x`
satisfy `dist (y t) x ≤ C exp (-κ t) dist (y 0) x` for all `t ≥ 0`.

Source: Duan and Pilyugin (2025), Theorems 3.1 and 4.3 (local exponential stability),
<https://doi.org/10.1137/24m1704890>. -/
def IsLocallyExponentiallyStable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  ∃ r > 0, ∃ C > 0, ∃ κ > 0, ∀ y : ℝ → Fin 3 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ P.Omega → dist (y 0) x < r →
      ∀ t, 0 ≤ t → dist (y t) x ≤ C * Real.exp (-κ * t) * dist (y 0) x

/-- An equilibrium `x` of the rescaled system is **unstable** relative to `Ω`: there is `r > 0`
such that arbitrarily close points of `Ω` start a solution segment, inside `Ω`, that reaches
distance at least `r` from `x`.

Source: Duan and Pilyugin (2025), Lemma 4.1 (instability), <https://doi.org/10.1137/24m1704890>. -/
def IsUnstable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  ∃ r > 0, ∀ s > 0, ∃ x₀ ∈ P.Omega, dist x₀ x < s ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → Fin 3 → ℝ, y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt y (P.field (y t)) t) ∧ (∀ t ∈ Icc 0 T, y t ∈ P.Omega) ∧
      r ≤ dist (y T) x

end Params

open Params

/-- **Washout and clogging in the biofilm chemostat** (Duan and Pilyugin). For admissible
parameters:

0. The rescaled field is the original field times `1 - w / w₀` where `w ≠ w₀` (the equilibria in
   `{w < w₀}` are therefore the same, Remark 3.3 of the source); `Ω` is forward invariant for the
   rescaled system; and the equilibria of the rescaled system on the boundary of `Ω` (not in its
   interior) are exactly the washout state `E₀ = (1, 0, 0)` and the clogged state
   `E_w = (1, 0, w₀)`.
1. (Theorem 3.1) With `A = f(1) - 1 - α` and `B = g(1) - β`, `E₀` is locally exponentially stable
   if and only if `A < 0`, `B < 0` and `A B > α β`.
2. (Theorem 3.2) If `E₀` is locally exponentially stable, it attracts every solution of the
   rescaled system starting in the interior of `Ω`.
3. (Clogged state) `E_w` is locally exponentially stable if `β < g(1)`; if `β > g(1)` it is a
   saddle with stable manifold `{w = w₀}`: the Jacobian has a positive eigenvalue, and a rescaled
   solution starting in `Ω` converges to `E_w` if and only if it starts on the face `{w = w₀}`.
4. (Lemma 4.1) If `E_w` is locally exponentially stable, then `E₀` is unstable.
5. (Lemma 4.2) For `β < g(1)`, a solution of the original system does not reach the clogged state
   in infinite time: no solution on `[0, ∞)` inside `{w < w₀}` converges to `E_w`. The source's
   proof assumes `ν = g(1) - β > 0`; the statement for `β = g(1)` is false in general (take
   `f = g = id`, `α = 2`, `β = g(1) = 1`, `w₀ = 1`: the rescaled time to reach `w₀` is infinite),
   and the case `β > g(1)` is not covered.
6. (Theorem 4.3) If `f(1) - α < 1`, there is `β₀ > 0` such that for every sloughing rate
   `0 < β < β₀` (the other data fixed), `E_w` attracts all interior solutions of the rescaled
   system.

Source: Duan and Pilyugin (2025), Theorems 2.1, 3.1, 3.2 and 4.3 and Lemmas 4.1 and 4.2 (numbering
as in arXiv:2411.05213), <https://doi.org/10.1137/24m1704890>. -/
theorem_wanted washout_and_clogging_in_biofilm_chemostat (P : Params) (hP : P.Admissible) :
    ((∀ x : Fin 3 → ℝ, x 2 ≠ P.w₀ → P.field x = (1 - x 2 / P.w₀) • P.originalField x) ∧
      (∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ P.Omega →
        ∀ t, 0 ≤ t → y t ∈ P.Omega) ∧
      (∀ x ∈ P.Omega, x ∉ P.OmegaInterior →
        (P.field x = 0 ↔ x = washout ∨ x = P.clogged))) ∧
    (P.IsLocallyExponentiallyStable washout ↔ P.A < 0 ∧ P.B < 0 ∧ P.α * P.β < P.A * P.B) ∧
    (P.IsLocallyExponentiallyStable washout →
      ∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) →
        y 0 ∈ P.OmegaInterior → Tendsto y atTop (𝓝 washout)) ∧
    (P.β < P.g 1 → P.IsLocallyExponentiallyStable P.clogged) ∧
    (P.g 1 < P.β →
      (∃ c : ℝ, 0 < c ∧ Module.End.HasEigenvalue
        (LinearMap.toMatrix' (fderiv ℝ P.field P.clogged).toLinearMap).toLin' c) ∧
      ∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ P.Omega →
        (y 0 2 = P.w₀ ↔ Tendsto y atTop (𝓝 P.clogged))) ∧
    (P.IsLocallyExponentiallyStable P.clogged → P.IsUnstable washout) ∧
    (P.β < P.g 1 → ¬ ∃ y : ℝ → Fin 3 → ℝ, y 0 ∈ P.Omega ∧
      (∀ t, 0 ≤ t → y t 2 < P.w₀ ∧ HasDerivAt y (P.originalField (y t)) t) ∧
      Tendsto y atTop (𝓝 P.clogged)) ∧
    (P.f 1 - P.α < 1 →
      ∃ β₀ > 0, ∀ b : ℝ, 0 < b → b < β₀ →
        ∀ y : ℝ → Fin 3 → ℝ,
          IsIntegralCurveOn y (fun _ => ({ P with β := b } : Params).field) (Ici 0) →
          y 0 ∈ P.OmegaInterior → Tendsto y atTop (𝓝 P.clogged))

end WantedExt.Biology.BiofilmChemostatWashoutWanted
