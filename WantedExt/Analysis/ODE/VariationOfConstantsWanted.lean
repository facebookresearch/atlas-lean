/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.Duhamel
public import Mathlib.Topology.Order.ProjIcc

open MeasureTheory

@[expose] public section

namespace MathlibExt.Analysis.ODE.DuhamelWanted

/-- **Variation of constants on a compact interval.** For a real Banach state space `X`,
a real normed input space `U`, bounded linear operators `A` and `B`, continuous input
`u : Set.Icc a b → U`, and initial state `x₀`, the exponential-plus-integral formula gives
the unique solution on `[a, b]` of `x' = A x + B u` with `x(a) = x₀`.
Derivatives are taken within `[a, b]`, so they are one-sided at the endpoints and impose
no condition when `a = b`. Subtype trajectories are represented for differentiation by
`Set.IccExtend`; only their values on the interval enter the derivative condition.

The clamped input `ū(t) = u(min(max(t, a), b))` is continuous and agrees with `u` on
`[a, b]`. Its whole-line Duhamel trajectory `z` solves the extended equation and restricts
to the interval solution. The integral uses `ū` to represent the subtype input; for
`t ∈ [a, b]` it only samples the original input. Uniqueness is on the interval.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional
Systems*, 2nd ed., Springer (1998), Appendix C, variation of parameters formula (C.26),
p. 488, http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf.
The Banach-space formulation, clamping, and interval uniqueness are the ATLAS page's
derivations from the whole-line `duhamel_variation_of_constants` prerequisite. -/
theorem_wanted variation_of_constants_on_Icc
    {X U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (A : X →L[ℝ] X) (B : U →L[ℝ] X) (a b : ℝ) (hab : a ≤ b)
    (u : Set.Icc a b → U) (hu : Continuous u) (x₀ : X) :
    let ū := Set.IccExtend hab u
    let z : ℝ → X := fun t => (NormedSpace.exp ((t - a) • A)) x₀ +
      ∫ s in a..t, (NormedSpace.exp ((t - s) • A)) (B (ū s))
    Continuous ū ∧
      (∀ t : ℝ, ū t = u ⟨min (max t a) b,
        ⟨le_min (le_max_right t a) hab, min_le_right (max t a) b⟩⟩) ∧
      (∀ t : Set.Icc a b, ū t = u t) ∧
      ∃ x : Set.Icc a b → X,
        (∀ t : Set.Icc a b, x t = (NormedSpace.exp (((t : ℝ) - a) • A)) x₀ +
          ∫ s in a..(t : ℝ), (NormedSpace.exp (((t : ℝ) - s) • A)) (B (ū s))) ∧
        x ⟨a, ⟨le_rfl, hab⟩⟩ = x₀ ∧
        (∀ t : Set.Icc a b, HasDerivWithinAt (Set.IccExtend hab x)
          (A (x t) + B (u t)) (Set.Icc a b) (t : ℝ)) ∧
        (∀ y : Set.Icc a b → X,
          y ⟨a, ⟨le_rfl, hab⟩⟩ = x₀ →
          (∀ t : Set.Icc a b, HasDerivWithinAt (Set.IccExtend hab y)
            (A (y t) + B (u t)) (Set.Icc a b) (t : ℝ)) → y = x) ∧
        z a = x₀ ∧
        (∀ t : ℝ, HasDerivAt z (A (z t) + B (ū t)) t) ∧
        (∀ t : Set.Icc a b, z t = x t)

end MathlibExt.Analysis.ODE.DuhamelWanted
