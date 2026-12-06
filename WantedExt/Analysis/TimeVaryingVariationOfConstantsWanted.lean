/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
public import MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants

open ControlTheory MeasureTheory Set
open MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants
open scoped Matrix Matrix.Norms.Operator

namespace MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstantsWanted

/-- **Variation of constants for time-varying linear systems.** For finite dimensions `n` and
`m`, continuous real matrix coefficients `A`, `B`, and input `u`, let `X` be any fundamental
matrix of `X' = A X`, invertible at every time. The transition `Φ(t,s) = X(t) X(s)⁻¹` is
independent of the fundamental matrix, satisfies `Φ(t,t) = I` and the composition law, and
has derivative `A(t) Φ(t,s)` in its first argument. For every initial pair `(t₀,x₀)`,
`x(t) = Φ(t,t₀)x₀ + ∫ s in t₀..t, Φ(t,s)B(s)u(s)` is the unique solution of
`x' = A(t)x + B(t)u(t)` with `x(t₀) = x₀`. The interval integral is oriented, including
times before `t₀`; no normalization of `X` is required.

The same conclusions hold on any compact interval `[a,b]` containing `t₀`, with continuity
and invertibility only on that interval, derivatives within the interval, and uniqueness
on the interval. These are one-sided derivatives at the endpoints when `a < b`; when
`a = b`, the derivative conditions within the singleton are vacuous.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, Appendix C.4, equations (C.24), (C.26), and Lemma/Exercise C.4.1(a)–(b),
pp. 487–488. This is the continuous finite-dimensional case of the result stated there.
<https://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf> -/
theorem_wanted time_varying_variation_of_constants {n m : ℕ}
    (A X : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (u : ℝ → Fin m → ℝ) :
    (∀ (hA : Continuous A) (hB : Continuous B) (hu : Continuous u)
      (hX : ∀ t, HasDerivAt X (A t * X t) t) (hi : ∀ t, IsUnit (X t).det),
      let Φ := transition X
      (∀ t, Φ t t = 1) ∧
        (∀ t s r, Φ t s * Φ s r = Φ t r) ∧
        (∀ t s, HasDerivAt (fun q => Φ q s) (A t * Φ t s) t) ∧
        (∀ (Y : ℝ → Matrix (Fin n) (Fin n) ℝ)
          (hY : ∀ t, HasDerivAt Y (A t * Y t) t) (hj : ∀ t, IsUnit (Y t).det),
          ∀ t s, Φ t s = transition Y t s) ∧
        ∀ (t₀ : ℝ) (x₀ : Fin n → ℝ),
          let x := variationOfConstants X B u t₀ x₀
          x t₀ = x₀ ∧
            (∀ t, HasDerivAt x ((A t).mulVec (x t) + (B t).mulVec (u t)) t) ∧
            ∀ (y : ℝ → Fin n → ℝ) (hy₀ : y t₀ = x₀)
              (hy : ∀ t, HasDerivAt y ((A t).mulVec (y t) + (B t).mulVec (u t)) t),
              y = x) ∧
    (∀ (a b t₀ : ℝ) (x₀ : Fin n → ℝ) (ht₀ : t₀ ∈ Icc a b)
      (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
      (hu : ContinuousOn u (Icc a b))
      (hX : ∀ t ∈ Icc a b, HasDerivWithinAt X (A t * X t) (Icc a b) t)
      (hi : ∀ t ∈ Icc a b, IsUnit (X t).det),
      let Φ := transition X
      let x := variationOfConstants X B u t₀ x₀
      (∀ t ∈ Icc a b, Φ t t = 1) ∧
        (∀ t ∈ Icc a b, ∀ s ∈ Icc a b, ∀ r ∈ Icc a b, Φ t s * Φ s r = Φ t r) ∧
        (∀ t ∈ Icc a b, ∀ s ∈ Icc a b,
          HasDerivWithinAt (fun q => Φ q s) (A t * Φ t s) (Icc a b) t) ∧
        (∀ (Y : ℝ → Matrix (Fin n) (Fin n) ℝ)
          (hY : ∀ t ∈ Icc a b, HasDerivWithinAt Y (A t * Y t) (Icc a b) t)
          (hj : ∀ t ∈ Icc a b, IsUnit (Y t).det),
          ∀ t ∈ Icc a b, ∀ s ∈ Icc a b, Φ t s = transition Y t s) ∧
        x t₀ = x₀ ∧
        (∀ t ∈ Icc a b,
          HasDerivWithinAt x ((A t).mulVec (x t) + (B t).mulVec (u t)) (Icc a b) t) ∧
        ∀ (y : ℝ → Fin n → ℝ) (hy₀ : y t₀ = x₀)
          (hy : ∀ t ∈ Icc a b,
            HasDerivWithinAt y ((A t).mulVec (y t) + (B t).mulVec (u t)) (Icc a b) t),
          EqOn y x (Icc a b))

end MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstantsWanted
