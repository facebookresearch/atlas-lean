/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Stability of an equilibrium of a delay equation

For a delay (retarded) differential equation the initial datum is a history rather than a
point: a solution is a path `x : ℝ → X` on the whole line, its values for `t ≤ 0` are the
history, and the equation constrains it for `t ≥ 0`. The notions below are stated for an
arbitrary solution relation `Sol : (ℝ → X) → Prop` on a pseudometric space `X` (for example,
"`x` is continuous and has the right derivative the equation gives at every `t ≥ 0`"), so that
different models share one API. The distance of the initial datum to an equilibrium `a` is
measured on the whole history: a history is `δ`-close to `a` when `dist (x s) a < δ` for every
`s ≤ 0`.

For scalar equations whose initial datum is the value at `t = 0`, see
`MathlibExt.Dynamics.EquilibriumStability`.

## Main definitions

* `IsLyapunovStable Sol a`: solutions in `Sol` whose history is close to `a` stay close to `a`
  for all `t ≥ 0`.
* `IsLocallyAttracting Sol a`: every solution in `Sol` whose history is close enough to `a`
  tends to `a`.
* `IsLocallyAsymptoticallyStable Sol a`: both.
-/

@[expose] public section

open Filter
open scoped Topology

namespace MathlibExt.Dynamics.DelayEquilibriumStability

variable {X : Type*} [PseudoMetricSpace X]

/-- **Lyapunov stability of an equilibrium of a delay equation.** `a` is Lyapunov stable for the
solutions `Sol` (paths `ℝ → X` whose values for `t ≤ 0` are their history): for every `ε > 0`
there is `δ > 0` such that every solution whose history satisfies `dist (x s) a < δ` for all
`s ≤ 0` satisfies `dist (x t) a < ε` for all `t ≥ 0`. -/
def IsLyapunovStable (Sol : (ℝ → X) → Prop) (a : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → X, Sol x → (∀ s ≤ 0, dist (x s) a < δ) →
    ∀ t, 0 ≤ t → dist (x t) a < ε

/-- **Local attractivity of an equilibrium of a delay equation.** `a` attracts the solutions
`Sol` (paths `ℝ → X` whose values for `t ≤ 0` are their history) that start near it: there is
`δ > 0` such that every solution whose history satisfies `dist (x s) a < δ` for all `s ≤ 0`
tends to `a` as `t → ∞`. -/
def IsLocallyAttracting (Sol : (ℝ → X) → Prop) (a : X) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → X, Sol x → (∀ s ≤ 0, dist (x s) a < δ) → Tendsto x atTop (𝓝 a)

/-- **Local asymptotic stability of an equilibrium of a delay equation.** `a` is locally
asymptotically stable for the solutions `Sol` (paths `ℝ → X` whose values for `t ≤ 0` are their
history): it is Lyapunov stable (`IsLyapunovStable`) and attracts every solution whose history
is close enough to it (`IsLocallyAttracting`). -/
def IsLocallyAsymptoticallyStable (Sol : (ℝ → X) → Prop) (a : X) : Prop :=
  IsLyapunovStable Sol a ∧ IsLocallyAttracting Sol a

-- Fewer solutions keep every notion: each is a statement about all solutions in `Sol`.
theorem IsLyapunovStable.mono {Sol Sol' : (ℝ → X) → Prop} {a : X} (h : IsLyapunovStable Sol a)
    (hSol : ∀ x, Sol' x → Sol x) : IsLyapunovStable Sol' a := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := h ε hε
  exact ⟨δ, hδ, fun x hx => hδε x (hSol x hx)⟩

theorem IsLocallyAttracting.mono {Sol Sol' : (ℝ → X) → Prop} {a : X}
    (h : IsLocallyAttracting Sol a) (hSol : ∀ x, Sol' x → Sol x) : IsLocallyAttracting Sol' a := by
  obtain ⟨δ, hδ, hδa⟩ := h
  exact ⟨δ, hδ, fun x hx => hδa x (hSol x hx)⟩

theorem IsLocallyAsymptoticallyStable.mono {Sol Sol' : (ℝ → X) → Prop} {a : X}
    (h : IsLocallyAsymptoticallyStable Sol a) (hSol : ∀ x, Sol' x → Sol x) :
    IsLocallyAsymptoticallyStable Sol' a :=
  ⟨h.1.mono hSol, h.2.mono hSol⟩

-- A solution whose history is as close to `a` as wanted but that leaves a fixed neighbourhood
-- of `a` at some time `t ≥ 0` shows that `a` is not Lyapunov stable.
theorem not_isLyapunovStable_of_escape {Sol : (ℝ → X) → Prop} {a : X} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ δ > 0, ∃ x : ℝ → X, Sol x ∧ (∀ s ≤ 0, dist (x s) a < δ) ∧
      ∃ t, 0 ≤ t ∧ ε ≤ dist (x t) a) :
    ¬ IsLyapunovStable Sol a := by
  intro hstab
  obtain ⟨δ, hδ, hδε⟩ := hstab ε hε
  obtain ⟨x, hx, hhist, t, ht, hesc⟩ := h δ hδ
  exact (hδε x hx hhist t ht).not_ge hesc

end MathlibExt.Dynamics.DelayEquilibriumStability
