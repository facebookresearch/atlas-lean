/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.Regret
public import MathlibExt.GameTheory.ZeroSumMinimax

@[expose] public section

namespace MathlibExt.GameTheory.Regret

open Matrix Convexity
open scoped BigOperators

/-- In a finite matrix game with nonempty action sets, row-minimizing value `v`, and
positive horizon `T`, a row learner with external regret at most `R` against the losses
induced by arbitrary mixed column play has average loss at most `v + R / T`.
The value is the infimum over mixed rows of the supremum over mixed columns, the loss
convention corresponding to `matrixGame_minimax`.

If the loss matrices sum to a constant `c`, the transposed second loss matrix has
row-minimizing value `c - v`. A column learner with regret at most `R₂` has average
loss at most `c - v + R₂ / T`; when both regrets are at most `R₁` and `R₂`, the first
player's average loss belongs to `[v - R₂ / T, v + R₁ / T]`.

Source: A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria",
in N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game
Theory*, Cambridge University Press, 2007, Chapter 4. -/
theorem_wanted matrixGame_averageLoss_le_value_add_regret
    {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (M : Matrix I J ℝ) (v : ℝ)
    (hvalue : (⨅ x : StdSimplex ℝ I, ⨆ y : StdSimplex ℝ J,
      x.weights ⬝ᵥ (M *ᵥ y.weights)) = v)
    {T : ℕ} (hT : 0 < T) (p : Fin T → I → ℝ) (q : Fin T → J → ℝ)
    (hp : ∀ t, IsSimplex (p t)) (hq : ∀ t, IsSimplex (q t)) :
    let loss₁ : Fin T → I → ℝ := fun t i => ∑ j, q t j * M i j
    let avg₁ := expectedLoss p loss₁ / (T : ℝ)
    (∀ (R : ℝ) (hregret : externalRegret p loss₁ ≤ R),
      avg₁ ≤ v + R / (T : ℝ)) ∧
    ∀ (s₂ : Matrix I J ℝ) (c : ℝ) (hsum : ∀ i j, M i j + s₂ i j = c),
      ((⨅ y : StdSimplex ℝ J, ⨆ x : StdSimplex ℝ I,
        y.weights ⬝ᵥ (s₂.transpose *ᵥ x.weights)) = c - v) ∧
      (let loss₂ : Fin T → J → ℝ := fun t j => ∑ i, p t i * s₂ i j
       (∀ (R₂ : ℝ) (hregret₂ : externalRegret q loss₂ ≤ R₂),
         expectedLoss q loss₂ / (T : ℝ) ≤ (c - v) + R₂ / (T : ℝ)) ∧
       ∀ (R₁ R₂ : ℝ) (hregret₁ : externalRegret p loss₁ ≤ R₁)
         (hregret₂ : externalRegret q loss₂ ≤ R₂),
         avg₁ ∈ Set.Icc (v - R₂ / (T : ℝ)) (v + R₁ / (T : ℝ)))

end MathlibExt.GameTheory.Regret
