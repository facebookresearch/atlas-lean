/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Disease-free invasion threshold with alternative food

Susceptible prey `s`, infected prey `i` and predators `p` of the nondimensional system

`s' = s (1 - s) - γ i s - a s p / (1 + α ξ + b s)`,
`i' = γ i s - β i p / (1 + α ξ) - d i`,
`p' = ε (s + c ξ) p / (1 + α ξ + b s) + η i p / (1 + α ξ) - e p`,

with all parameters positive: `γ` is the infection rate, predation on susceptibles is Holling
type II and on infected prey mass action, `ξ` is proportional to the biomass of a constant
alternative food and `α` is the ratio of the handling times of alternative food and prey. The
state order is `s, i, p`. Stability notions are relative to the nonnegative orthant and conditional
on forward integral curves; the instability clauses assert a feasible finite solution segment that
leaves a fixed neighbourhood.

Source: B. Sahoo and S. Poria, "Disease control in a food chain model supplying alternative
food", Applied Mathematical Modelling 37(8) (2013), 5653–5663, system (2) and Theorems 1–3,
<https://doi.org/10.1016/j.apm.2012.11.017>. The boundedness conditions `a ≥ ε` and `β ≥ η` and the
two-sided form of the stability statement are the page's corrections of the source's Theorems 1
and 3, which print boundedness for all positive parameters and only the sufficient stability
direction.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AlternativeFoodInvasionThresholdWanted

open Filter Set Topology

/-- The parameters of the diseased prey–predator system with alternative food.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
structure Params where
  /-- Infection rate `γ`.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  γ : ℝ
  /-- Predation rate `a` on susceptible prey.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  a : ℝ
  /-- Saturation `b` of the Holling type II response.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  b : ℝ
  /-- Ratio `α` of the handling times of alternative food and prey.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  α : ℝ
  /-- Biomass `ξ` of the alternative food.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  ξ : ℝ
  /-- Predation rate `β` on infected prey.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  β : ℝ
  /-- Death rate `d` of infected prey.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  d : ℝ
  /-- Conversion `ε` of susceptible prey and alternative food into predators.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  ε : ℝ
  /-- Quality `c` of the alternative food.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  c : ℝ
  /-- Conversion `η` of infected prey into predators.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  η : ℝ
  /-- Death rate `e` of predators.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
  e : ℝ

namespace Params

/-- All parameters are positive.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
structure Admissible (P : Params) : Prop where
  γ_pos : 0 < P.γ
  a_pos : 0 < P.a
  b_pos : 0 < P.b
  α_pos : 0 < P.α
  ξ_pos : 0 < P.ξ
  β_pos : 0 < P.β
  d_pos : 0 < P.d
  ε_pos : 0 < P.ε
  c_pos : 0 < P.c
  η_pos : 0 < P.η
  e_pos : 0 < P.e

/-- The vector field of the system on the state `x = (s, i, p)`.

Source: Sahoo and Poria (2013), system (2), <https://doi.org/10.1016/j.apm.2012.11.017>. -/
noncomputable def field (P : Params) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (1 - x 0) - P.γ * x 1 * x 0 - P.a * x 0 * x 2 / (1 + P.α * P.ξ + P.b * x 0),
    P.γ * x 1 * x 0 - P.β * x 1 * x 2 / (1 + P.α * P.ξ) - P.d * x 1,
    P.ε * (x 0 + P.c * P.ξ) * x 2 / (1 + P.α * P.ξ + P.b * x 0) +
      P.η * x 1 * x 2 / (1 + P.α * P.ξ) - P.e * x 2]

/-- The nonnegative orthant `ℝ³₊`.

Source: derived here from system (2) of Sahoo and Poria (2013),
<https://doi.org/10.1016/j.apm.2012.11.017>; not a statement of the source. -/
def Orthant : Set (Fin 3 → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- An equilibrium `x` of the system is **locally asymptotically stable** relative to the orthant:
forward integral curves starting in the orthant close enough to `x` stay arbitrarily close to it and
converge to it.

Source: derived here from system (2) of Sahoo and Poria (2013),
<https://doi.org/10.1016/j.apm.2012.11.017>; not a statement of the source. -/
def IsLocallyAsymptoticallyStable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  (∀ r > 0, ∃ s > 0, ∀ y : ℝ → Fin 3 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Orthant → dist (y 0) x < s →
      ∀ t, 0 ≤ t → dist (y t) x < r) ∧
  ∃ s > 0, ∀ y : ℝ → Fin 3 → ℝ,
    IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Orthant → dist (y 0) x < s →
      Tendsto y atTop (𝓝 x)

/-- An equilibrium `x` is **unstable** relative to the orthant: there is `r > 0` such that
arbitrarily close points of the orthant start a solution segment, inside the orthant, that reaches
distance at least `r` from `x`.

Source: derived here from system (2) of Sahoo and Poria (2013),
<https://doi.org/10.1016/j.apm.2012.11.017>; not a statement of the source. -/
def IsUnstable (P : Params) (x : Fin 3 → ℝ) : Prop :=
  ∃ r > 0, ∀ s > 0, ∃ x₀ ∈ Orthant, dist x₀ x < s ∧
    ∃ T : ℝ, 0 ≤ T ∧ ∃ y : ℝ → Fin 3 → ℝ, y 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivAt y (P.field (y t)) t) ∧ (∀ t ∈ Icc 0 T, y t ∈ Orthant) ∧
      r ≤ dist (y T) x

/-- The Jacobian matrix of the field at `x`.

Source: Sahoo and Poria (2013), Theorem 3 (the Jacobian at a disease-free equilibrium),
<https://doi.org/10.1016/j.apm.2012.11.017>. -/
noncomputable def jacobian (P : Params) (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (fderiv ℝ P.field x).toLinearMap

/-- The `(s, p)` block of the Jacobian at `x`: the rows and columns of the susceptible prey and
the predators.

Source: derived here from system (2) of Sahoo and Poria (2013),
<https://doi.org/10.1016/j.apm.2012.11.017>; not a statement of the source. -/
noncomputable def spBlock (P : Params) (x : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c => P.jacobian x (![0, 2] r) (![0, 2] c)

/-- The eigenvalue `a₂₂ = γ s̄ - β p̄ / (1 + α ξ) - d` of the Jacobian at a disease-free
equilibrium `(s̄, 0, p̄)`, in the direction of the infected prey.

Source: derived here from system (2) of Sahoo and Poria (2013),
<https://doi.org/10.1016/j.apm.2012.11.017>; not a statement of the source. -/
noncomputable def infectedEigenvalue (P : Params) (x : Fin 3 → ℝ) : ℝ :=
  P.γ * x 0 - P.β * x 2 / (1 + P.α * P.ξ) - P.d

end Params

open Params

/-- **Boundedness, the trivial and axial equilibria, and disease-free equilibria** of the diseased
prey–predator system with alternative food, for positive parameters.

1. If `e > ε c ξ`, `a ≥ ε` and `β ≥ η`, every solution starting in `ℝ³₊` is bounded, with
   `limsup (s + i + p) ≤ 1 / θ`, `θ = min {1, d, e - ε c ξ}`.
2. The trivial equilibrium `(0, 0, 0)` is unstable, and the axial equilibrium `(1, 0, 0)` is
   unstable if `γ > d` or `e < ε (1 + c ξ) / (1 + α ξ + b)`.
3. At a disease-free equilibrium `(s̄, 0, p̄)` the Jacobian has the eigenvalue
   `a₂₂ = γ s̄ - β p̄ / (1 + α ξ) - d`. The equilibrium is locally asymptotically stable if
   `a₂₂ < 0` and the `(s, p)` block of the Jacobian satisfies the Routh–Hurwitz conditions
   (negative trace, positive determinant), and unstable if `a₂₂ > 0`.

What the source states and what is corrected here (Sahoo and Poria (2013), Theorems 1–3, as
corrected on the page): the source does **not** prove item 1 with the added hypotheses `a ≥ ε` and
`β ≥ η` (its Theorem 1 prints boundedness for all positive parameters, and its proof needs them).
Its Theorem 2 prints the instability of the axial equilibrium under `γ > d` **and**
`e < ε (1 + c ξ) / (1 + α ξ + b)`, whereas its proof gives either condition, as stated in item 2.
Its Theorem 3 gives only a sufficient condition for stability, in terms of its coefficients
`Θ₁, Θ₂, Θ₃`; the actual `Θ₃` is `-a₂₂ det` of the `(s, p)` block, while the paper prints
`+ a₂₂ det`, so negative-determinant criteria would give a saddle. The criterion `det > 0` with
`a₂₂ < 0` for stability and the two-sided instability for `a₂₂ > 0` are corrections stated on the
page, not verbatim statements of the source.

Source: Sahoo and Poria (2013), system (2) and Theorems 1–3, as stated on the page,
<https://doi.org/10.1016/j.apm.2012.11.017>. -/
theorem_wanted boundedness_and_invasion_thresholds_with_alternative_food (P : Params)
    (hP : P.Admissible) :
    (P.ε * P.c * P.ξ < P.e → P.ε ≤ P.a → P.η ≤ P.β →
      ∀ y : ℝ → Fin 3 → ℝ, IsIntegralCurveOn y (fun _ => P.field) (Ici 0) → y 0 ∈ Orthant →
        (∃ M : ℝ, ∀ t, 0 ≤ t → y t 0 + y t 1 + y t 2 ≤ M) ∧
        ∀ σ > 0, ∀ᶠ t in atTop, y t 0 + y t 1 + y t 2 ≤
          1 / min 1 (min P.d (P.e - P.ε * P.c * P.ξ)) + σ) ∧
    P.IsUnstable ![0, 0, 0] ∧
    (P.d < P.γ ∨ P.e < P.ε * (1 + P.c * P.ξ) / (1 + P.α * P.ξ + P.b) →
      P.IsUnstable ![1, 0, 0]) ∧
    ∀ x : Fin 3 → ℝ, x ∈ Orthant → x 1 = 0 → P.field x = 0 →
      Module.End.HasEigenvalue (fderiv ℝ P.field x).toLinearMap (P.infectedEigenvalue x) ∧
      (P.infectedEigenvalue x < 0 → Matrix.trace (P.spBlock x) < 0 → 0 < Matrix.det (P.spBlock x) →
        P.IsLocallyAsymptoticallyStable x) ∧
      (0 < P.infectedEigenvalue x → P.IsUnstable x)

end WantedExt.Biology.Epidemiology.AlternativeFoodInvasionThresholdWanted
