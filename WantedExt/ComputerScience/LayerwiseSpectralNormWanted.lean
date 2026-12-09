/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.Backpropagation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Topology.EMetricSpace.Lipschitz

set_option autoImplicit false

namespace Cslib.MachineLearning.Backpropagation

open scoped Matrix Matrix.Norms.L2Operator BigOperators

/-- **Layerwise spectral-norm product bound on the Lipschitz constant.** Let `L ≥ 1`,
let the widths `d 0, …, d L` be positive, and let `N : Net d` have real weight matrices
`W k` and arbitrary biases `b k`. For `k + 1 < L`, its layer `k` applies the scalar
1-Lipschitz activation `φ` coordinatewise to `W k *ᵥ x + b k`; the layer with
`k + 1 = L` is affine, with no activation. Then, for all inputs `x, y`,
`‖N.forward L x - N.forward L y‖ ≤ (∏ k ∈ Finset.range L, ‖W k‖) * ‖x - y‖`.
All vector norms are Euclidean and all matrix norms are their induced spectral norms.
Here `W k` is the mathematical matrix $W_{k+1}$, so depth one is a single affine map.

Sources: M. Fazlyab, A. Robey, H. Hassani, M. Morari and G. J. Pappas,
*Efficient and accurate estimation of Lipschitz constants for deep neural networks*,
NeurIPS 2019, Section 2,
https://proceedings.neurips.cc/paper_files/paper/2019/hash/95e1533eb1b20a97777749fb94fdb944-Abstract.html;
A. Virmaux and K. Scaman, *Lipschitz regularity of deep neural networks: analysis and
efficient estimation*, NeurIPS 2018, Proposition 1 (Section 4),
https://proceedings.neurips.cc/paper/2018/hash/d54e99a6c03704e95e6965532dec148b-Abstract.html. -/
public theorem_wanted Net.norm_forward_sub_le_prod_spectral_norm
    {d : ℕ → ℕ} (N : Net d) (L : ℕ) (hL : 1 ≤ L)
    (hd : ∀ k ≤ L, 1 ≤ d k)
    (W : (k : ℕ) → Matrix (Fin (d (k + 1))) (Fin (d k)) ℝ)
    (b : (k : ℕ) → EuclideanSpace ℝ (Fin (d (k + 1))))
    (φ : ℝ → ℝ) (hφ : LipschitzWith 1 φ)
    (hhidden : ∀ k : ℕ, k + 1 < L →
      ∀ (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
        N.layer k x i = φ ((W k *ᵥ x) i + b k i))
    (houtput : ∀ k : ℕ, k + 1 = L →
      ∀ (x : EuclideanSpace ℝ (Fin (d k))) (i : Fin (d (k + 1))),
        N.layer k x i = (W k *ᵥ x) i + b k i) :
    ∀ x y : EuclideanSpace ℝ (Fin (d 0)),
      ‖N.forward L x - N.forward L y‖ ≤
        (∏ k ∈ Finset.range L, ‖W k‖) * ‖x - y‖

end Cslib.MachineLearning.Backpropagation
