/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.NeuralNetworks.BarronSpace
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # Discriminatory and sigmoidal activation functions (wanted statement)

Sigmoidal and discriminatory activations on the unit cube `I_n = [0, 1]^n`, and
finite single-hidden-layer superpositions, from G. Cybenko, *Approximation by
superpositions of a sigmoidal function*, Mathematics of Control, Signals, and
Systems 2(4) (1989), 303–314, Section 2.
-/

namespace Cslib.MachineLearning.Cybenko

open MeasureTheory Filter Topology

/-- Ridge function `x ↦ σ (yᵀx + θ)` on the unit cube, where `yᵀx = ∑ i, y i * x i`.

Source: G. Cybenko, *Approximation by superpositions of a sigmoidal function*,
Mathematics of Control, Signals, and Systems 2(4) (1989), Section 2,
`https://doi.org/10.1007/BF02551274`. -/
public def ridgeFunction (σ : ℝ → ℝ) (n : ℕ) (y : Fin n → ℝ) (θ : ℝ) :
    ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ :=
  fun x => σ ((∑ i, y i * (x : Fin n → ℝ) i) + θ)

/-- Bundle of the three Section 2 notions: the sigmoidal predicate, the
discriminatory predicate on `I_n`, and finite single-hidden-layer
superpositions. Specified by `discriminatorySigmoidalDefs`. -/
public structure DiscriminatorySigmoidalData (n : ℕ) where
  IsSigmoidal : (ℝ → ℝ) → Prop
  IsDiscriminatory : (ℝ → ℝ) → Prop
  singleHiddenLayerSuperpositions :
    (ℝ → ℝ) → Set (↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ)

/-- **Discriminatory and sigmoidal activation functions.** A function
$\sigma : \mathbb{R} \to \mathbb{R}$ is discriminatory on the unit cube $I_n = [0,1]^n$ if the only
finite signed regular Borel measure annihilating all ridge functions
$x \mapsto \sigma(y^\top x + \theta)$ is the zero measure.

Let $n \ge 1$ be an integer, let $I_n = [0, 1]^n$ be the $n$-dimensional unit cube, and let $M(I_n)$
denote the space of finite signed regular Borel measures on $I_n$.

A function $\sigma : \mathbb{R} \to \mathbb{R}$ is **sigmoidal** if it satisfies the two asymptotic
limits

$$ \lim_{t \to +\infty} \sigma(t) = 1, \qquad \lim_{t \to -\infty} \sigma(t) = 0. $$

A function $\sigma : \mathbb{R} \to \mathbb{R}$ is **discriminatory** on $I_n$ if, for every measure
$\mu \in M(I_n)$ for which the integrals exist, the vanishing condition

$$ \int_{I_n} \sigma(y^\top x + \theta)\, d\mu(x) = 0 \quad \text{for all } y \in \mathbb{R}^n
\text{ and } \theta \in \mathbb{R} $$

implies $\mu = 0$.

For any $\sigma : \mathbb{R} \to \mathbb{R}$, the linear space of finite single-hidden-layer
superpositions on $I_n$ consists of all functions $G : I_n \to \mathbb{R}$ of the form

$$ G(x) = \sum_{j=1}^{N} \alpha_j \sigma(y_j^\top x + \theta_j), $$

with $N \ge 1$, $\alpha_j, \theta_j \in \mathbb{R}$, and $y_j \in \mathbb{R}^n$.

Source: G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Mathematics of
Control, Signals, and Systems 2(4) (1989), 303–314, Section 2 (definitions of sigmoidal and
discriminatory functions). <https://doi.org/10.1007/BF02551274> -/
public def_wanted discriminatorySigmoidalDefs (n : ℕ) (hn : 1 ≤ n) :
    { D : DiscriminatorySigmoidalData n //
      (∀ σ : ℝ → ℝ, D.IsSigmoidal σ ↔
        (Tendsto σ atTop (𝓝 1) ∧ Tendsto σ atBot (𝓝 0))) ∧
      (∀ σ : ℝ → ℝ, D.IsDiscriminatory σ ↔
        ∀ μ : SignedMeasure ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n),
          (∀ y : Fin n → ℝ, ∀ θ : ℝ, μ.Integrable (ridgeFunction σ n y θ)) →
          (∀ y : Fin n → ℝ, ∀ θ : ℝ,
            ∫ᵛ x, ridgeFunction σ n y θ x ∂<•μ = 0) →
          μ = 0) ∧
      (∀ (σ : ℝ → ℝ) (G : ↥(CSLibExt.MachineLearning.NeuralNetworks.unitCube n) → ℝ),
        G ∈ D.singleHiddenLayerSuperpositions σ ↔
          ∃ (N : ℕ) (_ : 1 ≤ N) (α θ : Fin N → ℝ) (y : Fin N → Fin n → ℝ),
            ∀ x, G x = ∑ j, α j * ridgeFunction σ n (y j) (θ j) x) }

end Cslib.MachineLearning.Cybenko
