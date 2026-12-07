/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.DepthSeparationPieces
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Upper bound on linear regions of deep ReLU networks (wanted statement)

A feedforward ReLU network on `ℝ ^ n₀` with `L` hidden layers of widths
`n₁, …, nL` partitions input space into at most
`∏_{ℓ=1}^L ∑_{j=0}^{d_ℓ} C(n_ℓ, j)` maximal linear regions, where
`d_ℓ = min(n₀, …, n_{ℓ-1})` is the bottleneck dimension and a linear
region is a maximal connected open set on which every hidden neuron's
activation is constant. The ReLU activation `σ(t) = max(t, 0)` is
`Cslib.MachineLearning.DepthSeparation.relu`, coinciding with the
`posPart` in `IsReluNetUpTo`.

For constant width `n₁ = … = nL = n ≥ n₀`, each bottleneck dimension is
`n₀` and each factor equals `∑_{j=0}^{n₀} C(n, j)`, so the bound becomes
`(∑_{j=0}^{n₀} C(n, j))^L`, which for fixed `L` and `n₀` is `O(n^{L n₀})`
as `n → ∞`. The proof applies Zaslavsky's theorem inductively to each
layer's hyperplane arrangement on every region of the previous layers.

Sources: T. Serra, C. Tjandraatmadja, and S. Ramalingam, *Bounding and
counting linear regions of deep neural networks*, ICML 2018, PMLR 80,
4558–4567, §3 (product bound, credited to Montúfar (2017)); M. Raghu,
B. Poole, J. Kleinberg, S. Ganguli, and J. Sohl-Dickstein, *On the
expressive power of deep neural networks*, ICML 2017, PMLR 70,
2847–2854, Theorem 1 (constant-width bound).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.MachineLearning.DepthSeparationPieces

open Cslib.MachineLearning.Backpropagation

/-- Bottleneck dimension `d_ℓ = min(n₀, …, n_{ℓ-1})`: the minimum width
over the input layer and the hidden layers below layer `ℓ`. For `ℓ = 0`
this is the minimum over the empty set, defined as `0`; the bound only
evaluates it at `1 ≤ ℓ`. -/
def bottleneckDim (d : ℕ → ℕ) (ℓ : ℕ) : ℕ :=
  WithTop.untopD 0 (Finset.min (Finset.image d (Finset.range ℓ)))

/-- Activation-pattern constancy on `S`: every hidden neuron is active at
`x` iff it is active at `y`, for all `x, y ∈ S`. Activity is `0 < ·` of
a hidden ReLU output, i.e. positive pre-activation; each hidden unit is
then either identically inactive or an affine map on `S`. -/
def ActPatternConstOn (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (d 0)))) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ k < L, ∀ j : Fin (d (k + 1)),
    (0 < (Nnet.forward (k + 1) x) j ↔ 0 < (Nnet.forward (k + 1) y) j)

/-- Linear region of a ReLU network with `L` hidden layers: a maximal
connected open set on which the activation pattern of every hidden
neuron is constant (so the network is affine there when the output
layer is affine). -/
def IsLinearRegion (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (S : Set (EuclideanSpace ℝ (Fin (d 0)))) : Prop :=
  IsOpen S ∧ IsConnected S ∧ ActPatternConstOn d Nnet L S ∧
    ∀ T : Set (EuclideanSpace ℝ (Fin (d 0))),
      IsOpen T → IsConnected T → S ⊆ T → ActPatternConstOn d Nnet L T → T ⊆ S

/-- The set of linear regions of the network. -/
def linearRegions (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ) :
    Set (Set (EuclideanSpace ℝ (Fin (d 0)))) :=
  {S | IsLinearRegion d Nnet L S}

/-- Upper bound on linear regions of deep ReLU networks
(Serra–Tjandraatmadja–Ramalingam, ICML 2018, §3, after Montúfar (2017)):
a network with `L ≥ 1` hidden ReLU layers has finitely many linear
regions, at most `∏_{ℓ=1}^L ∑_{j=0}^{d_ℓ} C(n_ℓ, j)` with
`d_ℓ = min(n₀, …, n_{ℓ-1})`. `Nat.choose` is `0` for `j > n_ℓ`,
matching the page's binomial convention. Finiteness is stated
explicitly (the page's inequality presupposes a finite count); no
condition is placed on the output layer, which does not affect the
regions. For constant width `n_ℓ = n ≥ n₀` with input dimension `n₀`,
each bottleneck dimension is `n₀`, the product collapses to
`(∑_{j=0}^{n₀} C(n, j))^L`, and the region count satisfies that
simplified bound; for fixed `L ≥ 1` and input dimension `d 0 ≥ 1`, that
constant-width bound as a function of `n` is `O(n ^ (L * d 0))` as
`n → ∞` (Raghu et al., ICML 2017, Theorem 1). -/
theorem_wanted relu_linear_regions_le (d : ℕ → ℕ) (Nnet : Net d) (L : ℕ)
    (hL : 1 ≤ L) (hd0 : 1 ≤ d 0)
    (hpos : ∀ ℓ ∈ Finset.Icc 1 L, 1 ≤ d ℓ)
    (hN : IsReluNetUpTo d Nnet L) :
    ((linearRegions d Nnet L).Finite ∧
      (linearRegions d Nnet L).ncard ≤
        ∏ ℓ ∈ Finset.Icc 1 L,
          ∑ j ∈ Finset.range (bottleneckDim d ℓ + 1), Nat.choose (d ℓ) j)
    ∧ (∀ (n₀ n : ℕ), 1 ≤ n₀ → n₀ ≤ n → d 0 = n₀ →
        (∀ ℓ ∈ Finset.Icc 1 L, d ℓ = n) →
        (∀ ℓ ∈ Finset.Icc 1 L, bottleneckDim d ℓ = n₀) ∧
        (linearRegions d Nnet L).ncard ≤
          (∑ j ∈ Finset.range (n₀ + 1), Nat.choose n j) ^ L ∧
        (∏ ℓ ∈ Finset.Icc 1 L,
            ∑ j ∈ Finset.range (bottleneckDim d ℓ + 1), Nat.choose (d ℓ) j) =
          (∑ j ∈ Finset.range (n₀ + 1), Nat.choose n j) ^ L)
    ∧ (fun n : ℕ => (((∑ j ∈ Finset.range (d 0 + 1), Nat.choose n j) ^ L : ℕ) : ℝ))
        =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (L * d 0))

end Cslib.MachineLearning.DepthSeparationPieces
