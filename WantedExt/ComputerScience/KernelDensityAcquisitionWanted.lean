/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Monotone.Basic

/-!
# Kernel-density acquisition function (wanted statement)

Phoenics-style Bayesian-optimization acquisition: with `n ≥ 1` observations of
values `f` on a domain `X`, kernel densities `p` and the uniform density `u`,
the Nadaraya–Watson surrogate is `s x = (∑ k, f k * p k x) / (∑ k, p k x)` and
the acquisition family is
`α lam x = ((∑ k, f k * p k x) + lam * u x) / ((∑ k, p k x) + u x)`.
Both denominators are positive, so both functions are defined everywhere on
`X`; at each `x`, `α` is strictly increasing in `lam` with derivative
`u x / ((∑ k, p k x) + u x)`, which lies in `(0, 1]`.

Source: F. Häse, L. M. Roch, C. Kreisbeck and A. Aspuru-Guzik, *Phoenics: A
Bayesian Optimizer for Chemistry*, ACS Central Science 4 (2018) 1134–1145,
Eqs. 10–12 and Section III B–C (numbers from arXiv:1801.01469v1),
DOI `10.1021/acscentsci.8b00307`.

In the source `X` is measurable of positive finite volume, which makes the
uniform density positive and finite; the algebraic facts stated here use only
the positivity hypotheses `hp` and `hu`. The source searches by uniform
sampling with local refinement, returning an approximate minimizer, and
minimizes the objective (for maximization, negate the values and the whole
expression). The surrogate and `α 0` are different functions in general.
-/

set_option autoImplicit false

namespace Cslib.MachineLearning.BayesianOptimization

/-- Total kernel mass at `x`: `∑ k, p k x`. -/
public noncomputable def kernelSum {X : Type*} {n : ℕ} (p : Fin n → X → ℝ)
    (x : X) : ℝ :=
  ∑ k, p k x

/-- Value-weighted kernel mass at `x`: `∑ k, f k * p k x`. -/
public noncomputable def weightedSum {X : Type*} {n : ℕ} (f : Fin n → ℝ)
    (p : Fin n → X → ℝ) (x : X) : ℝ :=
  ∑ k, f k * p k x

/-- Nadaraya–Watson surrogate `s x = weightedSum / kernelSum`. -/
public noncomputable def kernelSurrogate {X : Type*} {n : ℕ} (f : Fin n → ℝ)
    (p : Fin n → X → ℝ) (x : X) : ℝ :=
  weightedSum f p x / kernelSum p x

/-- Kernel-density acquisition `α lam x`: the weighted sum plus `lam` copies of
the uniform density, over the kernel mass plus the uniform density. -/
public noncomputable def kernelAcquisition {X : Type*} {n : ℕ} (f : Fin n → ℝ)
    (p : Fin n → X → ℝ) (u : X → ℝ) (lam : ℝ) (x : X) : ℝ :=
  (weightedSum f p x + lam * u x) / (kernelSum p x + u x)

/-- Kernel-density acquisition (Phoenics, Eqs. 10–12): with `1 ≤ n`, positive
kernel densities `p` (`hp`) and positive uniform density `u` (`hu`), both
denominators are positive at `x`; `α` is strictly increasing in `lam` with
derivative `u x / ((∑ k, p k x) + u x)` at every `lam₀`, and that derivative
lies in `(0, 1]`. Positivity of `u` follows in the source from `X` having
positive finite volume. -/
public theorem_wanted kernelAcquisition_lambda_mono_deriv
    {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    (f : Fin n → ℝ) (p : Fin n → X → ℝ) (u : X → ℝ)
    (hp : ∀ k x, 0 < p k x) (hu : ∀ x, 0 < u x) (x : X) :
    0 < kernelSum p x ∧
    0 < kernelSum p x + u x ∧
    StrictMono (fun lam : ℝ => kernelAcquisition f p u lam x) ∧
    (∀ lam₀ : ℝ, HasDerivAt (fun lam : ℝ => kernelAcquisition f p u lam x)
      (u x / (kernelSum p x + u x)) lam₀) ∧
    0 < u x / (kernelSum p x + u x) ∧ u x / (kernelSum p x + u x) ≤ 1

end Cslib.MachineLearning.BayesianOptimization
