/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Cslib.Crypto.CircularRegression

open scoped BigOperators

/-- Real representative of an integer residue's angle modulo `p`. -/
noncomputable def angle (p : ℕ) (z : ℤ) : ℝ :=
  2 * Real.pi * (z : ℝ) / (p : ℝ)

/-- Integral representation of the modified Bessel function of order zero. -/
noncomputable def besselI0 (κ : ℝ) : ℝ :=
  (∫ θ in -Real.pi..Real.pi, Real.exp (κ * Real.cos θ)) / (2 * Real.pi)

/-- Von Mises density with location `μ` and concentration `κ`. -/
noncomputable def vonMisesDensity (μ κ θ : ℝ) : ℝ :=
  Real.exp (κ * Real.cos (θ - μ)) / (2 * Real.pi * besselI0 κ)

/-- Reciprocal of the scaling constant on the `p` angle classes. -/
noncomputable def gridNormalizer (p : ℕ) (κ μ : ℝ) : ℝ :=
  ∑ k : Fin p, vonMisesDensity μ κ (angle p (k.val : ℤ))

/-- Grid mass evaluated at a real representative of an observation. -/
noncomputable def gridMass (p : ℕ) (κ μ θ : ℝ) : ℝ :=
  vonMisesDensity μ κ θ / gridNormalizer p κ μ

/-- The objective, grid observation model, iteration rules, and their stated properties. -/
structure Procedure (m p : ℕ) (a b e : Fin m → ℤ) (s₀ : ℤ)
    (κ η initial ε : ℝ) where
  loss : ℝ → ℝ
  gridLikelihood : ℤ → ℝ
  iterates : ℕ → ℝ
  haltsAt : ℕ → Prop
  output : ℕ → ℤ
  loss_eq : ∀ s : ℝ, loss s =
    -∑ i, Real.cos (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s)
  gridLikelihood_eq : ∀ s : ℤ, gridLikelihood s =
    ∏ i, gridMass p κ (angle p (a i * s)) (angle p (b i))
  normalizer_invariant : ∀ j : ℤ,
    gridNormalizer p κ (angle p j) = gridNormalizer p κ 0
  gridLikelihood_le_iff : ∀ s s' : ℤ,
    gridLikelihood s ≤ gridLikelihood s' ↔ loss (s' : ℝ) ≤ loss (s : ℝ)
  loss_lower_bound : ∀ s : ℝ, -(m : ℝ) ≤ loss s
  loss_eq_neg_card_iff : ∀ s : ℝ, loss s = -(m : ℝ) ↔
    ∀ i, Real.cos (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * s) = 1
  noiseless_attainment : (∀ i, e i = 0) → loss (s₀ : ℝ) = -(m : ℝ)
  iterates_zero : iterates 0 = initial
  iterates_succ : ∀ t : ℕ, iterates (t + 1) = iterates t +
    η * (2 * Real.pi / (p : ℝ)) *
      ∑ i, (a i : ℝ) * Real.sin
        (angle p (b i) - (2 * Real.pi / (p : ℝ)) * (a i : ℝ) * iterates t)
  haltsAt_iff : ∀ t : ℕ, haltsAt t ↔
    loss (iterates t) ≤ -(m : ℝ) + ε ∧
      ∀ u : ℕ, u < t → ¬loss (iterates u) ≤ -(m : ℝ) + ε
  output_iff : ∀ (t : ℕ) (n : ℤ), output t = n ↔
    iterates t - 1 / 2 < (n : ℝ) ∧ (n : ℝ) ≤ iterates t + 1 / 2

/-- **Circular regression loss for one-dimensional LWE.** For prime `p`, a secret
`0 ≤ s₀ < p`, and realized integer samples `bᵢ ≡ aᵢ s₀ + eᵢ (mod p)`, the object consists
of the real objective `L(s) = -∑ᵢ cos(yᵢ - (2π/p)aᵢs)`, where `yᵢ = 2πbᵢ/p`, its
independent discrete von Mises grid likelihood with common concentration `κ > 0`, and the
specified iteration with learning rate `η > 0` and tolerance `ε > 0`. Angle representatives
enter only through periodic trigonometric functions. The iteration starts at `initial`,
stops at the first loss at most `-m + ε`, and selects the unique integer in
`(sₜ - 1/2, sₜ + 1/2]`, with half-integer ties rounded upward.

For integer locations `μ = 2πj/p`, grid rotations permute the support, so the normalizer
equals its value at zero. For integer candidate secrets, increasing the grid likelihood is
equivalent to decreasing the loss. At real candidates the same objective is a surrogate,
not a normalized likelihood. Its value is at least `-m`, with equality exactly when every
cosine equals one. If every error is zero, the modular sample equations imply attainment
at the true secret. These claims are fields of `Procedure`. The stopping condition may
never hold on noisy data; no convergence, termination, or recovery is asserted.

The deterministic statement applies to every realized integer error vector, including
samples from a centered discrete Gaussian. The Gaussian error law and the von Mises
observation model are distinct. Neither a decision LWE security assumption nor an unproved
Gaussian existence statement is a hypothesis.

Sources: K. Lauter, C. Yuanchen Li, K. Maughan, R. Newton, and M. Srivastava,
"Machine Learning for Modular Multiplication", Research Directions in Number Theory,
Association for Women in Mathematics Series 39, Springer, 2026,
https://doi.org/10.1007/978-3-032-11183-8_9, Section 2 (Definition 1, Sections 2.1–2.3,
Figure 1); arXiv:2402.19254v1, https://arxiv.org/abs/2402.19254v1, Section 2
(Definition 1, Sections 2.1–2.3, Figure 2.1). -/
def_wanted circularRegression {m : ℕ} (p : ℕ) (hp : Nat.Prime p)
    (a b e : Fin m → ℤ) (s₀ : ℤ) (hs₀ : 0 ≤ s₀ ∧ s₀ < (p : ℤ))
    (hLWE : ∀ i, Int.ModEq (p : ℤ) (b i) (a i * s₀ + e i))
    (κ : ℝ) (hκ : 0 < κ) (η : ℝ) (hη : 0 < η) (initial ε : ℝ) (hε : 0 < ε) :
    Procedure m p a b e s₀ κ η initial ε

end Cslib.Crypto.CircularRegression

end
