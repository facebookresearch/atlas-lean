/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ComplexDetailedBalance
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Hárs–Tóth Hungarian lemma characterizing mass-action polynomial ODEs

A polynomial vector field `P = (P_1, …, P_n)` on the nonnegative orthant is the mass-action
vector field of some reaction network exactly when, for every `i`, every monomial with a
negative coefficient in `P_i` contains the variable `x_i` (no negative cross-effects).

Conventions: a reaction network on species `X_1, …, X_n` (indexed by `Fin n`) is a finite set
`R` of pairs `(y, y')` of complexes `y ≠ y'` in `ℕ^n`, with rate constants `κ (y, y') > 0`; using
a `Finset` means each reaction occurs once (duplicate reactions are merged by adding rates).
The mass-action monomial `x^y = ∏_j x_j^{y_j}` is
`Domains.Biology.Dynamics.ComplexDetailedBalance.monomial`. Realizability compares the two
vector fields as functions on `[0, ∞)^n`. The statement also holds, trivially, for `n = 0`.

Sources: V. Hárs and J. Tóth, *On the inverse problem of reaction kinetics*, in: Qualitative
Theory of Differential Equations (Szeged, 1979), Colloq. Math. Soc. János Bolyai 30,
North-Holland, Amsterdam, 1981, 363–379.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open Domains.Biology.Dynamics.ComplexDetailedBalance

/-- The mass-action vector field `f(x) = ∑_{y → y'} κ_{y → y'} x^y (y' - y)` of the reaction
network with reaction set `R` (pairs `(y, y')` of reactant and product complexes) and rate
constants `κ`. Its `i`-th component is `∑_{(y, y') ∈ R} κ (y, y') x^y (y'_i - y_i)`.

Sources: V. Hárs and J. Tóth, Colloq. Math. Soc. János Bolyai 30 (1981), 363–379. -/
noncomputable def harsTothMassActionField {n : ℕ} (R : Finset ((Fin n → ℕ) × (Fin n → ℕ)))
    (κ : (Fin n → ℕ) × (Fin n → ℕ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ∑ r ∈ R, κ r * monomial x r.1 * ((r.2 i : ℝ) - (r.1 i : ℝ))

/-- A polynomial vector field `P : Fin n → MvPolynomial (Fin n) ℝ` is mass-action realizable
if there is a reaction network, a finite set `R` of reactions `y → y'` with complexes `y ≠ y'`
in `ℕ^n` and rate constants `κ r > 0` for `r ∈ R`, whose mass-action vector field agrees with
`P` at every point of the nonnegative orthant `[0, ∞)^n`.

Sources: V. Hárs and J. Tóth, Colloq. Math. Soc. János Bolyai 30 (1981), 363–379. -/
def HarsTothMassActionRealizable {n : ℕ} (P : Fin n → MvPolynomial (Fin n) ℝ) : Prop :=
  ∃ (R : Finset ((Fin n → ℕ) × (Fin n → ℕ))) (κ : (Fin n → ℕ) × (Fin n → ℕ) → ℝ),
    (∀ r ∈ R, r.1 ≠ r.2 ∧ 0 < κ r) ∧
    ∀ x : Fin n → ℝ, (∀ j, 0 ≤ x j) →
      ∀ i, MvPolynomial.eval x (P i) = harsTothMassActionField R κ x i

/-- The Hungarian lemma (Hárs–Tóth): a polynomial vector field `P` is mass-action realizable
iff it has no negative cross-effects, that is, for every `i` and every exponent `α ∈ ℕ^n`
whose coefficient in `P_i` is negative, `α_i ≥ 1`.

Sources: V. Hárs and J. Tóth, *On the inverse problem of reaction kinetics*, Colloq. Math. Soc.
János Bolyai 30, North-Holland, 1981, 363–379. -/
public theorem_wanted harsToth_massActionRealizable_iff {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) :
    HarsTothMassActionRealizable P ↔
      ∀ (i : Fin n) (α : Fin n →₀ ℕ), (P i).coeff α < 0 → 1 ≤ α i

/-- The equivalent form of the no-negative-cross-effect condition: for every `i`, the
polynomial `P_i(x_1, …, x_{i-1}, 0, x_{i+1}, …, x_n)`, obtained by substituting `0` for `x_i`,
has only nonnegative coefficients.

Sources: V. Hárs and J. Tóth, *On the inverse problem of reaction kinetics*, Colloq. Math. Soc.
János Bolyai 30, North-Holland, 1981, 363–379. -/
public theorem_wanted harsToth_noNegativeCrossEffect_iff_substitution {n : ℕ}
    (P : Fin n → MvPolynomial (Fin n) ℝ) :
    (∀ (i : Fin n) (α : Fin n →₀ ℕ), (P i).coeff α < 0 → 1 ≤ α i) ↔
      ∀ (i : Fin n) (α : Fin n →₀ ℕ),
        0 ≤ (MvPolynomial.aeval
          (Function.update (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℝ) i 0)
          (P i)).coeff α

/-- The zero vector field is mass-action realizable, by the empty reaction network.

Sources: V. Hárs and J. Tóth, *On the inverse problem of reaction kinetics*, Colloq. Math. Soc.
János Bolyai 30, North-Holland, 1981, 363–379. -/
public theorem_wanted harsToth_massActionRealizable_zero (n : ℕ) :
    HarsTothMassActionRealizable (0 : Fin n → MvPolynomial (Fin n) ℝ)

end WantedExt.Chemistry.StoichiometricKinetics
