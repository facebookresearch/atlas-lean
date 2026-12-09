/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SobolevMorrey

/-!
# Nondivergence-form second-order uniformly elliptic operators

A nondivergence-form linear second-order operator acts on twice-differentiable functions by a
symmetric principal symbol matrix, first-order terms and a zeroth-order term; it is uniformly
elliptic when the principal symbol is uniformly positive definite.

Sources: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, Section 6.1.1,
pp. 312–313, https://doi.org/10.1090/gsm/019; D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order*, Springer, 2001, Section 3.1, p. 31,
https://doi.org/10.1007/978-3-642-61798-0.
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.NondivergenceFormElliptic

open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open scoped ContDiff

/-- **Nondivergence-form second-order operator.** Let `U ⊆ ℝⁿ` be open, with coefficients
`aⁱʲ`, `bⁱ`, `c` on `U`. An operator `L` on functions `ℝⁿ → ℝ` is the nondivergence-form
operator with those coefficients when `aⁱʲ = aʲⁱ` on `U` and, for every `u ∈ C²(U)` and
`x ∈ U`, `(Lu)(x) = -∑ᵢⱼ aⁱʲ(x) u_{xᵢxⱼ}(x) + ∑ᵢ bⁱ(x) u_{xᵢ}(x) + c(x) u(x)`, with second
derivatives `partialDeriv i (partialDeriv j u) x` and first derivatives `partialDeriv i u x`. -/
def IsNondivergenceForm (n : ℕ) (U : Set (E n))
    (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c : E n → ℝ)
    (L : (E n → ℝ) → E n → ℝ) : Prop :=
  IsOpen U ∧
  (∀ i j x, x ∈ U → a i j x = a j i x) ∧
  (∀ u, ContDiffOn ℝ 2 u U → ∀ x ∈ U,
    L u x = -∑ i, ∑ j, a i j x * partialDeriv i (partialDeriv j u) x +
      ∑ i, b i x * partialDeriv i u x + c x * u x)

/-- **Nondivergence-form second-order uniformly elliptic operator.** Let `U ⊆ ℝⁿ` be open, with
coefficients `aⁱʲ`, `bⁱ`, `c` on `U` and constant `θ`. An operator `L` on functions `ℝⁿ → ℝ`
is uniformly elliptic with constant `θ` when it is the nondivergence-form operator with those
coefficients (`IsNondivergenceForm`), `0 < θ`, and `θ * ∑ᵢ ξᵢ² ≤ ∑ᵢⱼ aⁱʲ(x) ξᵢ ξⱼ` (that is,
`θ|ξ|² ≤ ∑ aⁱʲ ξᵢ ξⱼ`) for all `x ∈ U` and `ξ ∈ ℝⁿ`. -/
def IsUniformlyElliptic (n : ℕ) (U : Set (E n))
    (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c : E n → ℝ) (θ : ℝ)
    (L : (E n → ℝ) → E n → ℝ) : Prop :=
  IsNondivergenceForm n U a b c L ∧ 0 < θ ∧
    ∀ x ∈ U, ∀ ξ : Fin n → ℝ, θ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j

end MathlibExt.Analysis.PDE.NondivergenceFormElliptic
