/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Order.Bounds.Defs

namespace MathlibExt.Analysis.Numerical.ContractiveSolutionsWanted

/-- Two paths are contractive in the Euclidean norm on `[x₀, ∞)` if their distance
never increases between any ordered pair of times. For solutions of `y' = f(x, y)`,
this is Definition 14 of E. Süli, *Numerical Solution of Ordinary Differential
Equations*, Oxford lecture notes, 2 March 2022, Section 5. The printed `v(x₁)` on
the left is corrected to `v(x₂)`. -/
@[expose] public def ContractiveOn {m : ℕ} (x₀ : ℝ)
    (u v : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x₁ x₂ : ℝ, x₀ ≤ x₁ → x₁ ≤ x₂ → ‖u x₂ - v x₂‖ ≤ ‖u x₁ - v x₁‖

/-- **Exponential separation bound and contractivity for a normal linear system.**
Let `u` and `v` solve `y' = Ay` on `[x₀, ∞)`, with initial values `u₀` and `v₀`,
where `A` is a real normal matrix and every eigenvalue of its complexification
has negative real part. There is a maximum `μ` of these real parts, and for every
`x₀ ≤ x₁ ≤ x₂` the distance at `x₂` is at most `exp ((x₂ - x₁) * μ)` times the
distance at `x₁`. Consequently the two solutions are contractive in the Euclidean norm.

The condition `0 < m` ensures that the finite complex spectrum is nonempty, so its
maximum is attained. Derivatives are taken within the closed half-line, including
its endpoint. Normality is a sufficient condition for this Euclidean estimate;
negative eigenvalue real parts alone allow transient growth for nonnormal matrices.

See E. Süli, *Numerical Solution of Ordinary Differential Equations*, Mathematical
Institute, University of Oxford, 2 March 2022, Section 5, inequality (91) and
Definition 14: https://people.maths.ox.ac.uk/suli/nsodes.pdf. The printed left-hand
term `v(x₁)` in Definition 14 is corrected to `v(x₂)`. -/
theorem_wanted norm_sub_le_exp_and_contractiveOn_of_normal {m : ℕ} (hm : 0 < m)
    (A : Matrix (Fin m) (Fin m) ℝ)
    (hA : A * A.transpose = A.transpose * A)
    (hneg : ∀ ζ : ℂ,
      Module.End.HasEigenvalue (Matrix.toEuclideanLin (A.map (algebraMap ℝ ℂ))) ζ →
        ζ.re < 0)
    (x₀ : ℝ) (u v : ℝ → EuclideanSpace ℝ (Fin m))
    (u₀ v₀ : EuclideanSpace ℝ (Fin m))
    (hu : ∀ x ∈ Set.Ici x₀,
      HasDerivWithinAt u (Matrix.toEuclideanLin A (u x)) (Set.Ici x₀) x)
    (hv : ∀ x ∈ Set.Ici x₀,
      HasDerivWithinAt v (Matrix.toEuclideanLin A (v x)) (Set.Ici x₀) x)
    (hu₀ : u x₀ = u₀) (hv₀ : v x₀ = v₀) :
    ∃ μ : ℝ,
      IsGreatest (Complex.re ''
        {ζ : ℂ | Module.End.HasEigenvalue
          (Matrix.toEuclideanLin (A.map (algebraMap ℝ ℂ))) ζ}) μ ∧
      (∀ x₁ x₂ : ℝ, x₀ ≤ x₁ → x₁ ≤ x₂ →
        ‖u x₂ - v x₂‖ ≤ Real.exp ((x₂ - x₁) * μ) * ‖u x₁ - v x₁‖) ∧
      ContractiveOn x₀ u v

end MathlibExt.Analysis.Numerical.ContractiveSolutionsWanted
