/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants

/-!
# The transition matrix and variation of constants for time-varying linear systems

This collects in one statement the properties of the transition matrix
`Φ(t, s) = X(t) X(s)⁻¹` of an invertible fundamental matrix `X` of `x' = A(t) x` and the
variation of constants formula for `x' = A(t) x + B(t) u(t)`, on the real line and on a compact
interval. Each clause specializes a result of
`MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants` or
`MathlibExt.ControlTheory.TimeVarying.Transition`.

## References

* E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
  2nd ed., Springer, 1998, Appendix C.4, (C.24), (C.26) and Lemma/Exercise C.4.1(a)–(b),
  pp. 487–488.
-/

public section

open ControlTheory Set

namespace MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants

/-- **Variation of constants for time-varying linear systems.** Let $n, m \in \mathbb{N}$. For
matrix functions $X$ on $\mathbb{R}$, write $\Phi_X(t, s) = X(t) X(s)^{-1}$ (`transition X t s`)
and $x_X(t) = \Phi_X(t, t_0) x_0 + \int_{t_0}^t \Phi_X(t, s) B(s) u(s)\,ds$
(`variationOfConstants X B u t₀ x₀`), the integral being oriented, so that it changes sign when
$t < t_0$.

* **On the real line.** Let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$,
  $B : \mathbb{R} \to \mathbb{R}^{n \times m}$ and $u : \mathbb{R} \to \mathbb{R}^m$ be
  continuous, and let $X$ be a fundamental matrix of $x' = A(t) x$: $X'(t) = A(t) X(t)$ and
  $X(t)$ is invertible for every $t$. Then $\Phi_Y = \Phi_X$ for every other such fundamental
  matrix $Y$; for all $t, s, r$, $\Phi_X(t, t) = I$, $\Phi_X(t, s) \Phi_X(s, r) = \Phi_X(t, r)$
  and $\partial_t \Phi_X(t, s) = A(t) \Phi_X(t, s)$; and for all $t_0 \in \mathbb{R}$ and
  $x_0 \in \mathbb{R}^n$, $x = x_X$ satisfies $x(t_0) = x_0$ and
  $x'(t) = A(t) x(t) + B(t) u(t)$ for every $t$, and every $y$ with these two properties
  equals $x$.
* **On a compact interval.** Let $t_0 \in [a, b]$, let $A$, $B$ and $u$ be continuous on
  $[a, b]$, and let $X$ satisfy $X'(t) = A(t) X(t)$, as a derivative within $[a, b]$, and be
  invertible at every $t \in [a, b]$. Then for every $x_0$, $x = x_X$ satisfies
  $x(t_0) = x_0$ and $x'(t) = A(t) x(t) + B(t) u(t)$ within $[a, b]$ at every $t \in [a, b]$
  (one-sided at the endpoints), and every $y$ with these two properties equals $x$ on $[a, b]$.
  If $a = b$, the derivative conditions within the singleton impose no restriction.

Source: E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*,
2nd ed., Springer, 1998, Appendix C.4: the fundamental solution (C.24), the variation of
parameters formula (C.26) and Lemma/Exercise C.4.1(a)–(b), pp. 487–488. The independence of the
fundamental matrix and the compact-interval form are derived here. -/
theorem variationOfConstants_fundamental {n m : ℕ} :
    (∀ (A X : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
        (u : ℝ → Fin m → ℝ), Continuous A → Continuous B → Continuous u →
        (∀ t, HasDerivAt X (A t * X t) t) → (∀ t, IsUnit (X t).det) →
        (∀ Y : ℝ → Matrix (Fin n) (Fin n) ℝ, (∀ t, HasDerivAt Y (A t * Y t) t) →
          (∀ t, IsUnit (Y t).det) → ∀ t s, transition Y t s = transition X t s) ∧
        (∀ t, transition X t t = 1) ∧
        (∀ t s r, transition X t s * transition X s r = transition X t r) ∧
        (∀ t s, HasDerivAt (fun τ => transition X τ s) (A t * transition X t s) t) ∧
        ∀ (t₀ : ℝ) (x₀ : Fin n → ℝ), let x := variationOfConstants X B u t₀ x₀
          x t₀ = x₀ ∧ (∀ t, HasDerivAt x ((A t).mulVec (x t) + (B t).mulVec (u t)) t) ∧
            ∀ y : ℝ → Fin n → ℝ, y t₀ = x₀ →
              (∀ t, HasDerivAt y ((A t).mulVec (y t) + (B t).mulVec (u t)) t) → y = x) ∧
    ∀ (A X : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
      (u : ℝ → Fin m → ℝ) (a b t₀ : ℝ), t₀ ∈ Icc a b →
      ContinuousOn A (Icc a b) → ContinuousOn B (Icc a b) → ContinuousOn u (Icc a b) →
      (∀ t ∈ Icc a b, HasDerivWithinAt X (A t * X t) (Icc a b) t) →
      (∀ t ∈ Icc a b, IsUnit (X t).det) → ∀ x₀ : Fin n → ℝ,
        let x := variationOfConstants X B u t₀ x₀
        x t₀ = x₀ ∧
          (∀ t ∈ Icc a b, HasDerivWithinAt x ((A t).mulVec (x t) + (B t).mulVec (u t))
            (Icc a b) t) ∧
          ∀ y : ℝ → Fin n → ℝ, y t₀ = x₀ →
            (∀ t ∈ Icc a b, HasDerivWithinAt y ((A t).mulVec (y t) + (B t).mulVec (u t))
              (Icc a b) t) → EqOn y x (Icc a b) := by
  refine ⟨fun A X B u hA hB hu hX hi => ⟨fun Y hY hj t s => ?_, fun t => ?_, fun t s r => ?_,
    fun t s => transition_hasDerivAt X A t s (hX t),
    variationOfConstants_isSolution hA hB hu hX hi⟩,
    fun A X B u a b t₀ ht₀ hA hB hu hX hi x₀ =>
      variationOfConstants_isSolution_on_Icc ht₀ hA hB hu hX hi x₀⟩
  · exact transition_eq_of_fundamental hA hY hX s t (hj s) (hi s)
  · let _ := Matrix.invertibleOfIsUnitDet (X t) (hi t)
    exact transition_self X t
  · let _ := Matrix.invertibleOfIsUnitDet (X s) (hi s)
    exact transition_mul X t s r

end MathlibExt.Analysis.ODE.TimeVaryingVariationOfConstants
