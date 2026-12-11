/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

open scoped BigOperators

namespace WantedExt.Economics.SingleCrossingRandomUtilityModelWanted

def IsStrictLinearOrder (X : Type*) (r : X → X → Prop) : Prop :=
  (∀ x, ¬ r x x) ∧
  (∀ x y z, r x y → r y z → r x z) ∧
  (∀ x y, x ≠ y → r x y ∨ r y x)

abbrev StrictLinearOrder (X : Type*) := { r : X → X → Prop // IsStrictLinearOrder X r }

def IsGreatest (X : Type*) (P : StrictLinearOrder X) (A : Finset X) (x : X) : Prop :=
  x ∈ A ∧ ∀ y ∈ A, y ≠ x → P.val x y

def rumSupport (X : Type*) (mu : StrictLinearOrder X → ℝ) : Set (StrictLinearOrder X) :=
  { P | 0 < mu P }

structure SingleCrossingRandomUtilitySpecification (X : Type*) [Fintype X] [LinearOrder X] where
  IsStochasticChoice : (X → Finset X → ℝ) → Prop
  stochastic_iff : ∀ rho, IsStochasticChoice rho ↔
    ∀ A : Finset X, A.Nonempty →
      (∀ x, 0 ≤ rho x A ∧ rho x A ≤ 1) ∧
      (∀ x, rho x A > 0 → x ∈ A) ∧
      (∑ x ∈ A, rho x A = 1)
  IsRandomUtility : (StrictLinearOrder X → ℝ) → Prop
  randomUtility_iff : ∀ mu, IsRandomUtility mu ↔
    (∀ P, 0 ≤ mu P) ∧ (∑' P, mu P = 1)
  inducedChoice : (StrictLinearOrder X → ℝ) → X → Finset X → ℝ
  inducedChoice_eq : ∀ mu x A,
    inducedChoice mu x A =
      ∑' (P : { P : StrictLinearOrder X // IsGreatest X P A x }), mu P.val
  IsSingleCrossing : (StrictLinearOrder X → ℝ) → Prop
  singleCrossing_iff : ∀ mu, IsSingleCrossing mu ↔
    IsRandomUtility mu ∧
    ∃ (T : ℕ) (enum : Fin T → StrictLinearOrder X),
      Set.range enum = rumSupport X mu ∧
      ∀ x y : X, y < x → ∀ t s : Fin T, t < s →
        (enum t).val x y → (enum s).val x y
  IsScrumChoice : (X → Finset X → ℝ) → Prop
  scrumChoice_iff : ∀ rho, IsScrumChoice rho ↔
    IsStochasticChoice rho ∧
    ∃ mu : StrictLinearOrder X → ℝ, IsSingleCrossing mu ∧
      ∀ x A, A.Nonempty → rho x A = inducedChoice mu x A

/-- **Single-crossing random utility model.** Let `(X, ≻)` be a finite set with a strict
linear order, where `≻` is the `<` of `LinearOrder X` (so `x ≻ y` is `y < x`).
A stochastic choice function `ρ : X → Finset X → ℝ` satisfies, for every nonempty menu `A`:
`0 ≤ ρ x A ≤ 1` for all `x`, `ρ x A > 0 → x ∈ A`, and `∑ x ∈ A, ρ x A = 1`.
A strict linear order is an irreflexive, transitive, trichotomous relation; `P` ranges over
`StrictLinearOrder X`, and `IsGreatest X P A x` means `x` is the `P`-greatest element of `A`.
A random utility model `μ : StrictLinearOrder X → ℝ` satisfies `0 ≤ μ P` for all `P` and
`∑' P, μ P = 1`; it induces `ρ_μ x A = ∑' (P : IsGreatest X P A x), μ P`, and its support is
`{P | 0 < μ P}`. A random utility model `μ` is single-crossing (a SCRUM) when its support is
the range of an enumeration `Fin T → StrictLinearOrder X` with, for all `x ≻ y` and `t < s`,
`x P_t y → x P_s y`. A SCRUM stochastic choice function is a stochastic choice function equal
on every nonempty menu to `ρ_μ` for some single-crossing `μ`.

Stochastic choice functions are total functions examined only on nonempty menus; `b_P(A) = x`
is rendered as `IsGreatest X P A x`; the single-crossing listing is an enumeration whose range
is the support, repetitions allowed.

Source: J. Apesteguia, M. A. Ballester and J. Lu, "Single-crossing random utility models",
Econometrica 85(2) (2017), 661–674, https://doi.org/10.3982/ECTA14230, Section 2 (stochastic
choice functions, RUMs, the single-crossing condition). -/
public def_wanted singleCrossingRandomUtilityModel (X : Type*) [Fintype X] [LinearOrder X] :
    SingleCrossingRandomUtilitySpecification X

end WantedExt.Economics.SingleCrossingRandomUtilityModelWanted
