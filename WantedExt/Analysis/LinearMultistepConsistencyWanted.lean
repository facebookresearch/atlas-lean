/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.LinearMultistep
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped BigOperators

/-- An exact scalar IVP solution with its derivative on a nondegenerate closed interval. -/
def IsExactSolutionOn (f : ℝ → ℝ → ℝ) (x₀ X y₀ : ℝ) (y y' : ℝ → ℝ) : Prop :=
  x₀ < X ∧ y x₀ = y₀ ∧
    ∀ x ∈ Set.Icc x₀ X,
      HasDerivWithinAt y (y' x) (Set.Icc x₀ X) x ∧ y' x = f x (y x)

/-- Truncation error and the two consistency predicates, with their specifications. -/
structure LinearMultistepConsistencyData (k : ℕ) (α β : Fin (k + 1) → ℝ)
    (method : LinearMultistepData k) where
  /-- The normalized residual evaluated on a function and its derivative. -/
  truncationError (y y' : ℝ → ℝ) (x₀ h : ℝ) (n : ℕ) : ℝ
  /-- Consistency with a particular exact IVP solution. -/
  IsConsistentWith (f : ℝ → ℝ → ℝ) (x₀ X y₀ : ℝ) (y y' : ℝ → ℝ) : Prop
  /-- Consistency of the method on the interval. -/
  IsConsistent (x₀ X : ℝ) : Prop
  /-- The residual formula on the equally spaced mesh. -/
  truncationError_eq (y y' : ℝ → ℝ) (x₀ h : ℝ) (n : ℕ) (hh : 0 < h) :
    truncationError y y' x₀ h n =
      (∑ j : Fin (k + 1),
        (α j * y (x₀ + ((n + j.val : ℕ) : ℝ) * h) -
          h * β j * y' (x₀ + ((n + j.val : ℕ) : ℝ) * h))) /
        (h * method.sigma.eval 1)
  /-- A single step-size threshold controls every admissible window. -/
  isConsistentWith_iff (f : ℝ → ℝ → ℝ) (x₀ X y₀ : ℝ) (y y' : ℝ → ℝ) :
    IsConsistentWith f x₀ X y₀ y y' ↔
      IsExactSolutionOn f x₀ X y₀ y y' ∧
        ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ h : ℝ, 0 < h → h < δ → ∀ n : ℕ,
            x₀ + ((n + k : ℕ) : ℝ) * h ≤ X →
              |truncationError y y' x₀ h n| < ε
  /-- Consistency on a nondegenerate interval for every continuous field uniformly Lipschitz
  in the state variable. -/
  isConsistent_iff (x₀ X : ℝ) :
    IsConsistent x₀ X ↔ x₀ < X ∧
      ∀ f : ℝ → ℝ → ℝ,
        ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Set.Icc x₀ X ×ˢ Set.univ) →
        (∃ L : NNReal, ∀ x ∈ Set.Icc x₀ X, LipschitzWith L (f x)) →
        ∀ (y₀ : ℝ) (y y' : ℝ → ℝ), IsExactSolutionOn f x₀ X y₀ y y' →
          IsConsistentWith f x₀ X y₀ y y'

/-- **Truncation error and consistency of a linear multistep method.** For admissible
coefficients with `σ(1) ≠ 0`, construct the normalized exact-solution residual and the
consistency predicates specified by `LinearMultistepConsistencyData`. The normalization
is `h * σ(1)`, where `LinearMultistepData.sigma_eval_one` identifies `σ(1)` with
`∑ j, β j`. Steps are positive, and windows ending exactly at the right endpoint are included.

The interval is nondegenerate: `x₀ < X`, following the source's convention
`−∞ < x₀ < X < ∞`; real endpoints already ensure finiteness. This condition is required
both for an exact IVP solution and for method consistency.

The derivative `y'` is specified within the closed interval by `IsExactSolutionOn`, together
with the ODE and initial value; no derivative outside the interval is required. Consistency
with an IVP uses one positive threshold for all its admissible windows. Method consistency
quantifies over every exact solution of every field continuous on the interval times `ℝ`
and Lipschitz in the state variable with one constant uniform in time.

See E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes,
2 March 2022, §3.3, equation (46) and Definition 5,
<https://people.maths.ox.ac.uk/suli/nsodes.pdf>; and G. Dahlquist, *33 years of numerical
instability, Part I*, BIT 25 (1985), 188–204, §3,
<https://doi.org/10.1007/BF01934997>. -/
def_wanted linearMultistepConsistency (k : ℕ) (hk : 0 < k) (α β : Fin (k + 1) → ℝ)
    (hα : α (Fin.last k) ≠ 0) (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0)
    (hσ : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 ≠ 0) :
    LinearMultistepConsistencyData k α β (linearMultistepMethod k hk α β hα h₀)

end MathlibExt.Analysis.Numerical
