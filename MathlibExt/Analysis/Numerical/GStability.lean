/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.OneLegTwin
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# G-stability of the one-leg twin of a linear multistep method

Dahlquist's G-stability is a nonlinear stability notion for the one-leg twin of a linear
`k`-step method. A symmetric positive-definite `k × k` matrix `G` defines a weighted norm, the
G-norm, on blocks of `k` consecutive vectors of `ℝᵐ`. The method is G-stable when some such `G`
bounds the growth of the squared G-norm from one block to the next by the inner product of
`ρ(E)zₙ` and `σ(E)zₙ`, divided by `σ(1)²`, for every sequence `z` (`gStable`). For a dissipative
vector field this inner product is at most zero along the differences of two numerical solutions,
so a G-stable one-leg method is contractive in the G-norm.

## Main definitions

* `gStable k hk m α β hα h₀ hs`: the proposition that the one-leg twin of the linear `k`-step
  method with coefficients `α, β` is G-stable in dimension `m`, with its specification.

## References

* E. Süli, *Numerical Solution of Ordinary Differential Equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022, §5, the G-norm and Definition 17
  (p. 61), after Dahlquist (1975).
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped BigOperators

-- The G-norm of a block of `k` vectors of `ℝᵐ` for a `k × k` matrix `G`. It has no docstring, and
-- so no page of its own: the docstring of `gStable` states it.
@[nolint docBlame]
noncomputable def gNorm (k m : ℕ) (G : Matrix (Fin k) (Fin k) ℝ)
    (Z : Fin k → EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.sqrt (∑ i, ∑ j, G i j * inner ℝ (Z i) (Z j))

/-- **G-stability.** For a linear `k`-step method with `k > 0`, admissible real
coefficients `α, β`, and `s = σ(1) ≠ 0`, this defines the proposition that its
one-leg twin is G-stable in the fixed finite dimension `m`.
The twin is the relation `LinearMultistepData.IsOneLegStep`:
`ρ(E)yₙ = h s f(σ(E)yₙ / s)`, reducing to `ρ(E)yₙ = h f(σ(E)yₙ)` when `s = 1`.

Here `ℝᵐ` is `EuclideanSpace ℝ (Fin m)`, and `ρ(E)zₙ = ∑ j, αⱼ • zₙ₊ⱼ` and
`σ(E)zₙ = ∑ j, βⱼ • zₙ₊ⱼ`. For a symmetric positive-definite real `k × k` matrix
`G` and the newest-first block `Zₙ = (zₙ₊ₖ₋₁, …, zₙ)`, its G-norm is
`‖Zₙ‖_G = sqrt (∑ i, ∑ j, G i j * ⟪zₙ₊ₖ₋₁₋ᵢ, zₙ₊ₖ₋₁₋ⱼ⟫)` with zero-based
indices `i, j : Fin k`. G-stability holds exactly when one such `G` satisfies
`‖Zₙ₊₁‖_G² - ‖Zₙ‖_G² ≤ 2 ⟪ρ(E)zₙ, σ(E)zₙ⟫ / s²` for every sequence
`z : ℕ → ℝᵐ` and every `n : ℕ`. Symmetry and strict positive definiteness are
encoded together by `Matrix.PosDef`; the proposition is the subtype's value.

Source: E. Süli, *Numerical Solution of Ordinary Differential Equations*,
Mathematical Institute, University of Oxford, 2 March 2022, §5, the G-norm and
Definition 17 (after Dahlquist, 1975),
<https://people.maths.ox.ac.uk/suli/nsodes.pdf>. -/
def gStable (k : ℕ) (hk : 0 < k) (m : ℕ)
    (α β : Fin (k + 1) → ℝ)
    (hα : α (Fin.last k) ≠ 0) (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0)
    (hs : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 ≠ 0) :
    let method := linearMultistepMethod k hk α β hα h₀
    { P : Prop // P ↔
      ∃ G : Matrix (Fin k) (Fin k) ℝ, G.PosDef ∧
        ∀ (z : ℕ → EuclideanSpace ℝ (Fin m)) (n : ℕ),
          gNorm k m G (fun i => z (n + 1 + (k - 1 - i.val))) ^ 2 -
            gNorm k m G (fun i => z (n + (k - 1 - i.val))) ^ 2 ≤
          2 * inner ℝ
            (method.rho.sum fun j a => a • z (n + j))
            (method.sigma.sum fun j b => b • z (n + j)) / (method.sigma.eval 1) ^ 2 } :=
  ⟨_, by
    -- The statement keeps the hypothesis `σ(1) ≠ 0`, which the definition itself does not need.
    have _ := hs
    exact Iff.rfl⟩

end MathlibExt.Analysis.Numerical
