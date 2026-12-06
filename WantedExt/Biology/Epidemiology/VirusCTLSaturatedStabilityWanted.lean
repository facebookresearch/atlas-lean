/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Lyapunov stability of saturated equilibria in virus–CTL networks

The multi-epitope virus–CTL model of Browne and Smith and the stability of its
saturated equilibria (Theorem 1), with the global-stability conjecture.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted

open Filter Topology

/-- State `(x, y, Z)` of the virus–CTL network with `m` viral variants and `n`
CTL responses: uninfected target cells `x`, variant abundances `y` and response
abundances `Z`. -/
abbrev State (m n : ℕ) := ℝ × (Fin m → ℝ) × (Fin n → ℝ)

/-- Nonnegative states: `x ≥ 0`, `yᵢ ≥ 0` for every `i` and `Zⱼ ≥ 0` for every `j`. -/
def Nonneg {m n : ℕ} (s : State m n) : Prop :=
  0 ≤ s.1 ∧ (∀ i, 0 ≤ s.2.1 i) ∧ (∀ j, 0 ≤ s.2.2 j)

/-- Positive states: `x > 0`, `yᵢ > 0` for every `i` and `Zⱼ > 0` for every `j`. -/
def Positive {m n : ℕ} (s : State m n) : Prop :=
  0 < s.1 ∧ (∀ i, 0 < s.2.1 i) ∧ (∀ j, 0 < s.2.2 j)

/-- The set `Ω_y` of positive viral components of `e`. -/
noncomputable def suppY {m n : ℕ} (e : State m n) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => 0 < e.2.1 i)

/-- The set `Ω_z` of positive immune components of `e`. -/
noncomputable def suppZ {m n : ℕ} (e : State m n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun j => 0 < e.2.2 j)

/-- The positivity class `Γ_Ω` of `e`: nonnegative states with `x > 0` and the
same zero pattern in `y` and `Z`. -/
def PositivityClass {m n : ℕ} (e : State m n) : Set (State m n) :=
  {s | Nonneg s ∧ 0 < s.1 ∧ (∀ i, 0 < s.2.1 i ↔ 0 < e.2.1 i) ∧
    (∀ j, 0 < s.2.2 j ↔ 0 < e.2.2 j)}

/-- Parameters of the rescaled Browne–Smith model: basic reproduction numbers
`R`, killing rates `a`, and the positive rate constants `γ`, `σ`, `ρ`. -/
structure Params (m n : ℕ) where
  /-- Basic reproduction number `Rᵢ` of variant `i`. -/
  R : Fin m → ℝ
  /-- Killing rate `aᵢⱼ` of variant `i` by response `j`. -/
  a : Fin m → Fin n → ℝ
  /-- Rate constant `γᵢ` of variant `i`. -/
  γ : Fin m → ℝ
  /-- Rate constant `σⱼ` of response `j`. -/
  σ : Fin n → ℝ
  /-- Rate constant `ρⱼ` of response `j`. -/
  ρ : Fin n → ℝ

namespace Params

/-- The standing hypotheses: `Rᵢ, γᵢ, σⱼ, ρⱼ > 0` and `aᵢⱼ ≥ 0`. -/
structure Admissible {m n : ℕ} (P : Params m n) : Prop where
  R_pos : ∀ i, 0 < P.R i
  a_nonneg : ∀ i j, 0 ≤ P.a i j
  gamma_pos : ∀ i, 0 < P.γ i
  sigma_pos : ∀ j, 0 < P.σ j
  rho_pos : ∀ j, 0 < P.ρ j

/-- The vector field of the rescaled model on `(x, y, Z)` (Browne and Smith 2018,
system (2), numbered as in arXiv:1705.01188v2): `ẋ = 1 - x - x ∑ᵢ Rᵢ yᵢ`, `ẏᵢ = γᵢ yᵢ (Rᵢ x - 1 - ∑ⱼ aᵢⱼ Zⱼ)` and
`Żⱼ = (σⱼ / ρⱼ) Zⱼ (∑ᵢ aᵢⱼ yᵢ - ρⱼ)`. -/
noncomputable def field {m n : ℕ} (P : Params m n) (s : State m n) :
    State m n :=
  (1 - s.1 - s.1 * ∑ i, P.R i * s.2.1 i,
    (fun i => P.γ i * s.2.1 i * (P.R i * s.1 - 1 - ∑ j, P.a i j * s.2.2 j)),
    (fun j => (P.σ j / P.ρ j) * s.2.2 j * (∑ i, P.a i j * s.2.1 i - P.ρ j)))

/-- Equilibria of the model: `field e = 0`, that is, all three right-hand sides vanish at `e`. -/
def IsEquilibrium {m n : ℕ} (P : Params m n) (e : State m n) : Prop :=
  P.field e = 0

/-- Saturation (Browne and Smith 2018, Section 3, numbered as in arXiv:1705.01188v2): no missing
population can invade `e`, that is, `Rᵢ x* - 1 - ∑_{j ∈ Ω_z} aᵢⱼ Zⱼ* ≤ 0` for every `i ∉ Ω_y` and
`∑_{i ∈ Ω_y} aᵢⱼ yᵢ* - ρⱼ ≤ 0` for every `j ∉ Ω_z`, where `Ω_y`, `Ω_z` are the positive
viral and immune components of `e = (x*, y*, Z*)`. -/
def Saturated {m n : ℕ} (P : Params m n) (e : State m n) : Prop :=
  (∀ i : Fin m, i ∉ suppY e →
    P.R i * e.1 - 1 - ∑ j ∈ suppZ e, P.a i j * e.2.2 j ≤ 0)
  ∧ (∀ j : Fin n, j ∉ suppZ e →
    ∑ i ∈ suppY e, P.a i j * e.2.1 i - P.ρ j ≤ 0)

/-- Strict saturation (Browne and Smith 2018, Section 3, numbered as in arXiv:1705.01188v2): the
saturation inequalities hold strictly, `Rᵢ x* - 1 - ∑_{j ∈ Ω_z} aᵢⱼ Zⱼ* < 0` for every `i ∉ Ω_y` and
`∑_{i ∈ Ω_y} aᵢⱼ yᵢ* - ρⱼ < 0` for every `j ∉ Ω_z`. -/
def StrictSaturated {m n : ℕ} (P : Params m n) (e : State m n) : Prop :=
  (∀ i : Fin m, i ∉ suppY e →
    P.R i * e.1 - 1 - ∑ j ∈ suppZ e, P.a i j * e.2.2 j < 0)
  ∧ (∀ j : Fin n, j ∉ suppZ e →
    ∑ i ∈ suppY e, P.a i j * e.2.1 i - P.ρ j < 0)

/-- `e` is the unique equilibrium in its positivity class: every equilibrium `e'` in the
positivity class `Γ_Ω` of `e` equals `e`. -/
def UniqueInClass {m n : ℕ} (P : Params m n) (e : State m n) : Prop :=
  ∀ e' ∈ PositivityClass e, P.IsEquilibrium e' → e' = e

/-- Forward solutions on `[0, ∞)`: `x` has derivative `field (x t)` at every
`t ≥ 0`. -/
def IsSolution {m n : ℕ} (P : Params m n) (x : ℝ → State m n) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (P.field (x t)) t

/-- Lyapunov stability of `e` relative to nonnegative initial states: for every `ε > 0` there
is `δ > 0` such that every forward solution `x` with `x 0` nonnegative and
`dist (x 0) e < δ` has `dist (x t) e < ε` for every `t ≥ 0`. -/
def LyapunovStable {m n : ℕ} (P : Params m n) (e : State m n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → State m n, P.IsSolution x →
    Nonneg (x 0) → dist (x 0) e < δ → ∀ t, 0 ≤ t → dist (x t) e < ε

/-- Persistent variants still targeted by persistent responses:
`{i ∈ Ω_y : aᵢⱼ > 0` for some `j ∈ Ω_z}`. -/
noncomputable def targeted {m n : ℕ} (P : Params m n) (e : State m n) :
    Finset (Fin m) := by
  classical
  exact (suppY e).filter (fun i => ∃ j ∈ suppZ e, 0 < P.a i j)

/-- **Browne–Smith global-stability conjecture.** The proposition that a nonnegative saturated
equilibrium that is the unique equilibrium in its positivity class with strict
saturation inequalities is globally asymptotically stable for positive
solutions, with no restriction on the number of targeted persistent variants.

Source: C. J. Browne and H. L. Smith, Journal of Mathematical Biology 77 (2018) 1833–1870,
Section 3, Conjecture 1 (numbered as in arXiv:1705.01188v2). -/
def GlobalStabilityConjecture {m n : ℕ} (P : Params m n) (e : State m n) :
    Prop :=
  (P.Admissible ∧ Nonneg e ∧ P.IsEquilibrium e ∧ P.Saturated e ∧
    P.UniqueInClass e ∧ P.StrictSaturated e) →
  (P.LyapunovStable e ∧
    ∀ x : ℝ → State m n, P.IsSolution x → Positive (x 0) →
      Tendsto x atTop (𝓝 e))

end Params

/-- **Lyapunov stability of saturated equilibria (Browne–Smith, Theorem 1).**
Let `e = (x*, y*, Z*)` be a nonnegative equilibrium of the rescaled
multi-epitope virus–CTL model with admissible parameters. If `e` is saturated,
then it is Lyapunov stable and `x(t) → x*` for every positive solution. If
moreover `e` is the unique equilibrium in its positivity class `Γ_Ω` and the
saturation inequalities are strict, then the missing populations go extinct
(`yᵢ(t) → 0` for `i ∉ Ω_y` and `Zⱼ(t) → 0` for `j ∉ Ω_z`), the surviving
populations are uniformly persistent (each eventually bounded below by a
positive level independent of the solution, i.e. of the initial condition),
and their time averages converge to `yᵢ*` and `Zⱼ*`. If in addition at
most two persistent variants are still targeted by persistent responses, then
`e` attracts every positive solution, hence is globally asymptotically stable
with the Lyapunov stability above. Global stability without the restriction to
at most two targeted variants is the open conjecture recorded as
`Params.GlobalStabilityConjecture`.

Sources: C. J. Browne and H. L. Smith, "Dynamics of Virus and Immune Response
in Multi-Epitope Network", Journal of Mathematical Biology 77 (2018) 1833–1870,
https://doi.org/10.1007/s00285-018-1224-z, Sections 2–3 (model (2), Theorem 1 and
Conjecture 1, numbered as in the arXiv version). Preprint: arXiv:1705.01188v2 (2018),
https://doi.org/10.48550/arXiv.1705.01188. -/
public theorem_wanted saturated_stability (m n : ℕ) (P : Params m n)
    (hP : P.Admissible) (e : State m n) (h_nonneg : Nonneg e)
    (h_eq : P.IsEquilibrium e) (h_sat : P.Saturated e) :
    (P.LyapunovStable e ∧
      ∀ x : ℝ → State m n, P.IsSolution x → Positive (x 0) →
        Tendsto (fun t => (x t).1) atTop (𝓝 e.1))
    ∧ ((P.UniqueInClass e ∧ P.StrictSaturated e) →
      (∀ i : Fin m, i ∉ suppY e → ∀ x : ℝ → State m n, P.IsSolution x →
        Positive (x 0) → Tendsto (fun t => (x t).2.1 i) atTop (𝓝 0))
      ∧ (∀ j : Fin n, j ∉ suppZ e → ∀ x : ℝ → State m n, P.IsSolution x →
        Positive (x 0) → Tendsto (fun t => (x t).2.2 j) atTop (𝓝 0))
      ∧ (∀ i : Fin m, i ∈ suppY e → ∃ δ > 0, ∀ x : ℝ → State m n,
        P.IsSolution x → Positive (x 0) → ∀ᶠ t in atTop, δ ≤ (x t).2.1 i)
      ∧ (∀ j : Fin n, j ∈ suppZ e → ∃ δ > 0, ∀ x : ℝ → State m n,
        P.IsSolution x → Positive (x 0) → ∀ᶠ t in atTop, δ ≤ (x t).2.2 j)
      ∧ (∀ i : Fin m, i ∈ suppY e → ∀ x : ℝ → State m n, P.IsSolution x →
        Positive (x 0) → Tendsto
          (fun T : ℝ => T⁻¹ * ∫ t in (0:ℝ)..T, (x t).2.1 i) atTop (𝓝 (e.2.1 i)))
      ∧ (∀ j : Fin n, j ∈ suppZ e → ∀ x : ℝ → State m n, P.IsSolution x →
        Positive (x 0) → Tendsto
          (fun T : ℝ => T⁻¹ * ∫ t in (0:ℝ)..T, (x t).2.2 j) atTop (𝓝 (e.2.2 j))))
    ∧ (((P.UniqueInClass e ∧ P.StrictSaturated e) ∧ (P.targeted e).card ≤ 2) →
      ∀ x : ℝ → State m n, P.IsSolution x → Positive (x 0) →
        Tendsto x atTop (𝓝 e))

end WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted
