/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Physiology.HuxleyMoments
public import Domains.Biology.Physiology.HuxleyMomentEquations
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Order.Interval.Set.OrdConnected

@[expose] public section

namespace WantedExt.Biology.UniformDistributionMomentApproximationWanted

open MeasureTheory Domains.Biology.Physiology.HuxleyMoments

def finitePiecewisePolynomial (f : ℝ → ℝ) : Prop :=
  ∃ m : ℕ, ∃ s : Fin m → Set ℝ, ∃ p : Fin m → Polynomial ℝ,
    (∀ i, (s i).OrdConnected ∧ MeasurableSet (s i)) ∧
    (∀ x, ∃ i, x ∈ s i) ∧
    (∀ i x, x ∈ s i → f x = (p i).eval x)

noncomputable def uniformDensity (M0 M1 M2 x : ℝ) : ℝ :=
  let x0 := M1 / M0
  let Δ := Real.sqrt 3 / M0 * Real.sqrt (M0 * M2 - M1 ^ 2)
  if x ∈ Set.Icc (x0 - Δ) (x0 + Δ) then
    M0 ^ 2 / (2 * Real.sqrt 3 * Real.sqrt (M0 * M2 - M1 ^ 2))
  else 0

noncomputable def uniformLoss (f g : ℝ → ℝ) (k : ℕ) (M0 M1 M2 : ℝ) : ℝ :=
  ∫ x : ℝ, x ^ k * (f x + g x) * uniformDensity M0 M1 M2 x

/-- **Uniform distribution-moment approximation.** For real shortening velocity `v` and
binding and unbinding rates `f`, `g`, define the predicate on three real moment trajectories
on an open time domain `I` by the following conditions at every `t ∈ I`.
The moments satisfy `M0(t) > 0` and `M0(t) M2(t) > M1(t)^2`. With
`x0 = M1 / M0` and `Δ = √3 / M0 * √(M0 M2 - M1^2)`, the attachment field is
`n(x,t) = M0^2 / (2 √3 √(M0 M2 - M1^2))` on `[x0 - Δ, x0 + Δ]` and zero elsewhere,
and its raw moments of orders zero, one and two are `M0(t)`, `M1(t)` and `M2(t)`.
Writing `φ̃_k = ∫ x, x^k (f(x) + g(x)) n(x,t)` and `b_k = bindingMoment f k`,
the trajectories have ordinary derivatives satisfying
`M0' = b_0 - φ̃_0`, `M1' + v(t) M0 = b_1 - φ̃_1`, and
`M2' + 2 v(t) M1 = b_2 - φ̃_2`.
Finite piecewise polynomiality means a finite cover of the real line by measurable
order-connected sets on each of which the rate equals a real polynomial; singleton
pieces allow arbitrary breakpoint values. Integrability of `x^k f(x)` for `k ≤ 2`
is explicit so the binding moments are finite Lebesgue integrals. The object is the
solution predicate of this closed system, with no assertion of solution existence.

Source: G. M. Donovan, "Generalized distribution-moment approximation for kinetic theories
of muscular contraction", Mathematical Biosciences 329 (2020), 108455,
https://doi.org/10.1016/j.mbs.2020.108455, pp. 2–4, §§2.2.1 and 2.2.3,
uniform form (19), partial moments (20)–(21), and the closed system in §2.2.3. -/
def_wanted uniform_distribution_moment_approximation
    (I : Set ℝ) (hI : IsOpen I) (v f g : ℝ → ℝ)
    (hf : finitePiecewisePolynomial f) (hg : finitePiecewisePolynomial g)
    (hbinding : ∀ k : ℕ, k ≤ 2 → Integrable (fun x : ℝ => x ^ k * f x)) :
    { approximation : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → Prop //
      ∀ M0 M1 M2,
        let n := fun x t => uniformDensity (M0 t) (M1 t) (M2 t) x
        approximation M0 M1 M2 ↔ ∀ t ∈ I,
          0 < M0 t ∧ M1 t ^ 2 < M0 t * M2 t ∧
          rawMoment n 0 t = M0 t ∧
          rawMoment n 1 t = M1 t ∧
          rawMoment n 2 t = M2 t ∧
          HasDerivAt M0
            (bindingMoment f 0 - uniformLoss f g 0 (M0 t) (M1 t) (M2 t)) t ∧
          HasDerivAt M1
            (bindingMoment f 1 - uniformLoss f g 1 (M0 t) (M1 t) (M2 t) -
              v t * M0 t) t ∧
          HasDerivAt M2
            (bindingMoment f 2 - uniformLoss f g 2 (M0 t) (M1 t) (M2 t) -
              2 * v t * M1 t) t }

end WantedExt.Biology.UniformDistributionMomentApproximationWanted
