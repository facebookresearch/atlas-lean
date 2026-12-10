/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Van der Corput oscillatory integral lemma

If a smooth real phase on a bounded interval has `k`-th derivative bounded
below in magnitude by `1`, the oscillatory integral of `e^{iλφ}` decays at rate
`λ^{-1/k}`, uniformly in the interval, with a constant depending only on `k`;
with an amplitude, integration by parts gives the corresponding weighted bound.
-/

public section

namespace WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted

open MeasureTheory

/-- **Van der Corput oscillatory integral lemma.** Let `k ≥ 1` and let
`φ ∈ C^k([a, b]; ℝ)` with `|φ^{(k)}(x)| ≥ 1` on `[a, b]`, where `φ'` is
monotone (in either direction) when `k = 1`. Then there is a constant
`c > 0` depending only on `k`, namely `c = 5 * 2 ^ (k - 1) - 2`, such
that for every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x)‖ ≤ c * lam ^ (-1 / k)`, and moreover for
every amplitude `ψ ∈ C^1([a, b]; ℂ)` and every `lam > 0`,
`‖∫ x in a..b, exp (i * lam * φ x) * ψ x‖ ≤ c * lam ^ (-1 / k) * (‖ψ b‖ + ∫ x in a..b, ‖ψ' x‖)`.

All derivatives are interval derivatives on `Set.Icc a b`: `φ^{(k)}` is
`iteratedDerivWithin`, while `φ'` and `ψ'` are `derivWithin`. The constant is
chosen before `a`, `b`, `φ` and `lam`, so it is independent of them. No
integrability hypothesis is needed: the integrands are continuous on `[a, b]`
since `φ` and `ψ` are continuously differentiable there.

Sources: E. M. Stein, _Harmonic Analysis: Real-Variable Methods,
Orthogonality, and Oscillatory Integrals_, Princeton University Press (1993),
Ch. VIII, §1.2, Proposition 2 and Corollary, pp. 332–334
(https://doi.org/10.1515/9781400883929). -/
theorem_wanted van_der_corput_oscillatory_integral
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ c : ℝ, 0 < c ∧ c = 5 * (2 : ℝ) ^ (k - 1) - 2 ∧
      ∀ (a b : ℝ) (hab : a < b) (φ : ℝ → ℝ)
      (hφ : ContDiffOn ℝ k φ (Set.Icc a b))
      (hφk : ∀ x ∈ Set.Icc a b, 1 ≤ |iteratedDerivWithin k φ (Set.Icc a b) x|)
      (hmono : k = 1 → MonotoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b) ∨
        AntitoneOn (derivWithin φ (Set.Icc a b)) (Set.Icc a b)),
      (∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I)‖ ≤
          c * lam ^ (-1 / (k : ℝ))) ∧
      (∀ (ψ : ℝ → ℂ), ContDiffOn ℝ 1 ψ (Set.Icc a b) → ∀ lam : ℝ, 0 < lam →
        ‖∫ x in a..b, Complex.exp (↑(lam * φ x) * Complex.I) * ψ x‖ ≤
          c * lam ^ (-1 / (k : ℝ)) *
            (‖ψ b‖ + ∫ x in a..b, ‖derivWithin ψ (Set.Icc a b) x‖))

end WantedExt.Analysis.VanDerCorputOscillatoryIntegralWanted
