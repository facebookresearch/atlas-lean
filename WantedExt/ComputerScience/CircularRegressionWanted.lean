/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.CircularRegression
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Cslib.Crypto.CircularRegression

open scoped BigOperators

/-- **Circular regression loss for one-dimensional LWE.** For prime `p`, a secret `0 ≤ s₀ < p`,
and realized integer samples `bᵢ ≡ aᵢ s₀ + eᵢ (mod p)`, take the real objective
`L(s) = -∑ᵢ cos(yᵢ - (2π/p)aᵢs)` (`loss`), where `yᵢ = 2πbᵢ/p`, and its independent discrete von
Mises grid likelihood (`gridLikelihood`) with common concentration `κ > 0`. Angle
representatives enter only through periodic trigonometric functions.

For integer locations `μ = 2πj/p`, grid rotations permute the support, so the normalizer equals
its value at zero. For integer candidate secrets, a larger grid likelihood is equivalent to a
smaller loss. The loss is at least `-m`, with equality exactly when every cosine equals one. If
every error is zero, the loss at the true secret is `-m`.

Sources: K. Lauter, C. Yuanchen Li, K. Maughan, R. Newton, and M. Srivastava,
"Machine Learning for Modular Multiplication", Research Directions in Number Theory,
Association for Women in Mathematics Series 39, Springer, 2026,
https://doi.org/10.1007/978-3-032-11183-8_9, Section 2 (Definition 1, Sections 2.1–2.3,
Figure 1); arXiv:2402.19254v1, https://arxiv.org/abs/2402.19254v1, Section 2
(Definition 1, Sections 2.1–2.3, Figure 2.1). -/
theorem_wanted circularRegression_spec {m : ℕ} (p : ℕ) (hp : Nat.Prime p)
    (a b e : Fin m → ℤ) (s₀ : ℤ) (hs₀ : 0 ≤ s₀ ∧ s₀ < (p : ℤ))
    (hLWE : ∀ i, Int.ModEq (p : ℤ) (b i) (a i * s₀ + e i))
    (κ : ℝ) (hκ : 0 < κ) :
    (∀ j : ℤ, gridNormalizer p κ (angle p j) = gridNormalizer p κ 0) ∧
    (∀ s s' : ℤ, gridLikelihood p κ a b s ≤ gridLikelihood p κ a b s' ↔
      loss p a b (s' : ℝ) ≤ loss p a b (s : ℝ)) ∧
    (∀ s : ℝ, -(m : ℝ) ≤ loss p a b s) ∧
    (∀ s : ℝ, loss p a b s = -(m : ℝ) ↔
      ∀ i, Real.cos (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s) = 1) ∧
    ((∀ i, e i = 0) → loss p a b (s₀ : ℝ) = -(m : ℝ))

end Cslib.Crypto.CircularRegression

end
