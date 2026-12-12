/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Characteristic values and linear stability of delayed neural fields

A neural field with propagation delays is linearized at a stationary state; the spectrum of the
generator of the linearized semigroup is the spectrum of the leak term together with the
characteristic values, the zeros of the characteristic operator `Δ(λ) = λ + L₀ - J(λ)`. Only
finitely many of them lie in a half-plane strictly to the right of the leak spectrum, the
semigroup is eventually norm continuous, and the sign of the rightmost characteristic value
decides the stability of the stationary state, for the linearized and then the nonlinear
equation.

The semigroup and its generator are carried as data here, with the properties that define
them, since the repository has no theory of strongly continuous semigroups; the spectra of the
generator are defined from its resolvent, its eigenvectors and the Fredholm property, as usual
for an unbounded operator.

## Source

R. Veltz and O. Faugeras, "Stability of the stationary solutions of neural field equations with
propagation delays", *Journal of Mathematical Neuroscience* 1 (2011), 1,
doi:10.1186/2190-8567-1-1: Section 2 (the model, Eq. (1) and the sigmoid of Eq. (2)),
Definition 3.2, Lemma 3.3, Proposition 3.4, Lemma 3.6 and Corollaries 3.5, 3.7 and 3.8.
-/

@[expose] public section

open Asymptotics Filter Set
open scoped Topology

namespace WantedExt.Biology.Neuroscience.DelayedNeuralFieldWanted

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- `(T, D, A)` is a strongly continuous semigroup on `H` with generator `A` of domain `D`. -/
structure IsSemigroupWithGenerator (T : ℝ → H →L[ℂ] H) (D : Submodule ℂ H)
    (A : H →ₗ[ℂ] H) : Prop where
  at_zero : T 0 = 1
  compose : ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), T (s + t) = (T s).comp (T t)
  strongly_continuous : ∀ x : H, ContinuousOn (fun t => T t x) (Ici 0)
  mem_domain : ∀ x : H, x ∈ D ↔ ∃ y : H,
    Tendsto (fun t : ℝ => t⁻¹ • (T t x - x)) (𝓝[>] (0 : ℝ)) (𝓝 y)
  generator : ∀ x ∈ D,
    Tendsto (fun t : ℝ => t⁻¹ • (T t x - x)) (𝓝[>] (0 : ℝ)) (𝓝 (A x))

/-- The resolvent set of an operator `A` with domain `D`: the `λ` for which `λ - A` has a
bounded two-sided inverse from `H` onto `D`. -/
def resolventSetOf (D : Submodule ℂ H) (A : H →ₗ[ℂ] H) : Set ℂ :=
  {lam | ∃ R : H →L[ℂ] H, (∀ x, R x ∈ D) ∧ (∀ x, lam • R x - A (R x) = x) ∧
    ∀ x ∈ D, R (lam • x - A x) = x}

/-- The spectrum of an operator with a domain. -/
def spectrumOf (D : Submodule ℂ H) (A : H →ₗ[ℂ] H) : Set ℂ :=
  (resolventSetOf D A)ᶜ

/-- The point spectrum: the eigenvalues with an eigenvector in the domain. -/
def pointSpectrumOf (D : Submodule ℂ H) (A : H →ₗ[ℂ] H) : Set ℂ :=
  {lam | ∃ x ∈ D, x ≠ 0 ∧ A x = lam • x}

/-- The operator `λ - A` read on the domain `D`. -/
noncomputable def shiftOnDomain (D : Submodule ℂ H) (A : H →ₗ[ℂ] H) (lam : ℂ) : D →ₗ[ℂ] H :=
  (lam • (LinearMap.id : H →ₗ[ℂ] H) - A).comp D.subtype

/-- The essential spectrum of an operator with a domain: the `λ` for which `λ - A`, read on the
domain, fails to be Fredholm — a finite-dimensional kernel and a closed range of finite
codimension. -/
def essentialSpectrumOf (D : Submodule ℂ H) (A : H →ₗ[ℂ] H) : Set ℂ :=
  {lam | ¬ (FiniteDimensional ℂ (LinearMap.ker (shiftOnDomain D A lam)) ∧
    IsClosed (LinearMap.range (shiftOnDomain D A lam) : Set H) ∧
    FiniteDimensional ℂ (H ⧸ LinearMap.range (shiftOnDomain D A lam)))}

/-- The data of a linearized delayed neural field: the leak rates of the `p` populations, the
delayed connectivity operators `J(λ)` on the space `E` of fields, the maximal delay, and the
semigroup of the linearized equation on the phase space `H` with its generator. -/
structure LinearizedField (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] where
  /-- The number of populations. -/
  p : ℕ
  /-- The leak rates, all positive. -/
  l : Fin p → ℝ
  /-- The maximal propagation delay. -/
  τm : ℝ
  /-- The leak operator on fields. -/
  L₀ : E →L[ℂ] E
  /-- The delayed connectivity `J(λ)`, compact for every `λ`. -/
  J : ℂ → E →L[ℂ] E
  /-- The solution semigroup of the linearized equation. -/
  T : ℝ → H →L[ℂ] H
  /-- The domain of its generator. -/
  D : Submodule ℂ H
  /-- Its generator. -/
  A : H →ₗ[ℂ] H
  /-- The stationary state of the nonlinear equation, as a point of the phase space. -/
  Vf : H
  /-- The semiflow of the nonlinear equation on the phase space. -/
  Φ : ℝ → H → H

/-- The hypotheses of the model: positive leak rates and maximal delay, a leak operator whose
spectrum is the set of leak rates with a minus sign, compact connectivity operators depending
holomorphically on `λ`, and a strongly continuous semigroup with generator `A`. -/
structure LinearizedField.Valid {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (F : LinearizedField E H) : Prop where
  leak_pos : ∀ i, 0 < F.l i
  delay_pos : 0 < F.τm
  populations : 0 < F.p
  leak_spectrum : spectrum ℂ F.L₀ = (fun i => ((F.l i : ℂ))) '' univ
  compact : ∀ lam : ℂ, IsCompactOperator (F.J lam)
  analytic : ∀ x : E, AnalyticOn ℂ (fun lam => F.J lam x) univ
  semigroup : IsSemigroupWithGenerator F.T F.D F.A
  flow_zero : F.Φ 0 = id
  flow_add : ∀ s ≥ (0 : ℝ), ∀ t ≥ (0 : ℝ), F.Φ (s + t) = F.Φ s ∘ F.Φ t
  stationary : ∀ t ≥ (0 : ℝ), F.Φ t F.Vf = F.Vf
  linearization : ∀ t ≥ (0 : ℝ),
    (fun x => F.Φ t (F.Vf + x) - F.Vf - F.T t x) =o[𝓝 (0 : H)] fun x => x

/-- The characteristic operator `Δ(λ) = λ + L₀ - J(λ)` on the space of fields. -/
noncomputable def LinearizedField.charOp {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (F : LinearizedField E H) (lam : ℂ) : E →L[ℂ] E :=
  lam • (1 : E →L[ℂ] E) + F.L₀ - F.J lam

/-- The characteristic values: the `λ` at which the characteristic operator is not
injective. -/
def LinearizedField.charValues {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (F : LinearizedField E H) : Set ℂ :=
  {lam | ¬ Function.Injective (F.charOp lam)}

/-- **The spectrum of the generator of a delayed neural field** (Proposition 3.4 and
Corollaries 3.5 and 3.7 of the source).

For a linearized delayed neural field satisfying the hypotheses above:

1. the essential spectrum of the generator is the spectrum of the leak operator,
   `{-l₁, …, -l_p}`;
2. the spectrum of the generator is at most countable and is the spectrum of the leak operator
   together with the characteristic values, and every characteristic value outside the leak
   spectrum is an isolated eigenvalue whose generalized eigenspace is finite dimensional;
3. for every `ε > 0` only finitely many characteristic values have real part at least
   `-min_i l_i + ε`.

The page records that the source states part 3 for the open half-plane `ℜλ > -min_i l_i`,
which does not hold there; this is its corrected form with a margin.

Source: Veltz and Faugeras, J. Math. Neurosci. 1 (2011) 1, Definition 3.2, Lemma 3.3,
Proposition 3.4 and Corollaries 3.5 and 3.7. -/
theorem_wanted delayed_neural_field_spectrum
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (F : LinearizedField E H) (hF : F.Valid) :
    essentialSpectrumOf F.D F.A = spectrum ℂ F.L₀ ∧
      (spectrumOf F.D F.A).Countable ∧
      spectrumOf F.D F.A = spectrum ℂ F.L₀ ∪ F.charValues ∧
      (∀ lam ∈ F.charValues \ spectrum ℂ F.L₀,
        lam ∈ pointSpectrumOf F.D F.A ∧
          ∃ U ∈ 𝓝 lam, U ∩ spectrumOf F.D F.A = {lam}) ∧
      ∀ ε > 0, {lam ∈ F.charValues |
        -(⨅ i, F.l i) + ε ≤ lam.re}.Finite

/-- **Stability of a stationary state of a delayed neural field** (Lemma 3.6 and Corollary 3.8
of the source). The semigroup of the linearized equation is norm continuous after the maximal
delay; the zero solution of the linearized equation is asymptotically stable exactly when every
point of the point spectrum of the generator has negative real part, that real part having a
largest value; and in that case the stationary state of the nonlinear equation is
asymptotically stable as well, in the sense that every solution starting close enough to it in
the phase space converges to it.

Source: Veltz and Faugeras, J. Math. Neurosci. 1 (2011) 1, Lemma 3.6 and Corollary 3.8. -/
theorem_wanted delayed_neural_field_stability
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (F : LinearizedField E H) (hF : F.Valid) :
    (∀ t > F.τm, ContinuousAt F.T t) ∧
      ((∀ x : H, Tendsto (fun t => F.T t x) atTop (𝓝 0)) ↔
        ∃ s < (0 : ℝ), IsGreatest ((fun lam : ℂ => lam.re) '' pointSpectrumOf F.D F.A) s) ∧
      ((∃ s < (0 : ℝ), IsGreatest ((fun lam : ℂ => lam.re) '' pointSpectrumOf F.D F.A) s) →
        (∀ ε > 0, ∃ δ > 0, ∀ x : H, ‖x‖ < δ → ∀ t ≥ (0 : ℝ),
            ‖F.Φ t (F.Vf + x) - F.Vf‖ < ε) ∧
          ∃ δ > 0, ∀ x : H, ‖x‖ < δ →
            Tendsto (fun t => F.Φ t (F.Vf + x)) atTop (𝓝 F.Vf))

end WantedExt.Biology.Neuroscience.DelayedNeuralFieldWanted
