/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.LagrangeDuality
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

namespace WantedExt.Analysis.SlaterAffineEqualityWanted

open MathlibExt.Analysis.Convex.LagrangeDuality

/-- Strong duality and dual attainment under Slater's condition for a convex program with
inequalities and affine equalities. The functions take values in `(-∞, +∞]`, encoded by `EReal`
with `⊥` excluded. Convexity is stated on each effective domain, and `D` is their intersection.
All uses of `toReal` in the optimization values are restricted to `D`, where the values are finite.

A Slater point lies in the relative interior of `D`, satisfies `A x = b`, and strictly satisfies
all nonlinear inequalities. An affine inequality needs only nonpositivity: the affine alternative
in `hslater` identifies the entire extended-real function with a real-valued affine map.
The dual infimum is over all of `D`; equality multipliers are unrestricted. Strong duality holds
also for an unbounded primal problem, and the dual optimum is attained when its value exceeds `⊥`.

Source: S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
§5.2.3, problem (5.25), conditions (5.26)–(5.27), and the dual-attainment assertion following them;
https://web.stanford.edu/~boyd/cvxbook/. -/
theorem_wanted dualValue_eq_primalValue_and_attained_of_slater
    (n m p : ℕ) (f₀ : (Fin n → ℝ) → EReal) (f : Fin m → (Fin n → ℝ) → EReal)
    (A : Matrix (Fin p) (Fin n) ℝ) (b : Fin p → ℝ) (D : Set (Fin n → ℝ))
    (hf₀_bot : ∀ x, f₀ x ≠ ⊥) (hf_bot : ∀ i x, f i x ≠ ⊥)
    (hf₀ : ConvexOn ℝ {x | f₀ x < ⊤} (fun x => (f₀ x).toReal))
    (hf : ∀ i, ConvexOn ℝ {x | f i x < ⊤} (fun x => (f i x).toReal))
    (hD : D = {x | f₀ x < ⊤ ∧ ∀ i, f i x < ⊤})
    (hslater : ∃ x ∈ intrinsicInterior ℝ D, A.mulVec x = b ∧
      ∀ i, f i x ≤ 0 ∧
        (f i x < 0 ∨ ∃ a : (Fin n → ℝ) →ᵃ[ℝ] ℝ, ∀ y, f i y = (a y : EReal))) :
    let f₀r := fun x => (f₀ x).toReal
    let fr := fun i x => (f i x).toReal
    let pstar := primalValue {x | x ∈ D ∧ A.mulVec x = b} f₀r fr
    let g := fun (μ : Fin m → ℝ) (ν : Fin p → ℝ) =>
      dualFunction D (fun x => f₀r x + dotProduct ν (A.mulVec x - b)) fr μ
    let dstar := ⨆ (ν : Fin p → ℝ),
      dualValue D (fun x => f₀r x + dotProduct ν (A.mulVec x - b)) fr
    dstar = pstar ∧
      (⊥ < dstar → ∃ (μ : Fin m → ℝ) (ν : Fin p → ℝ), 0 ≤ μ ∧ g μ ν = dstar)

end WantedExt.Analysis.SlaterAffineEqualityWanted
