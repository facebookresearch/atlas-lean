/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Wanted: binary random choices identify private information -/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace WantedExt.Economics

def IsLottery {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

def IsBelief {S : Type*} [Fintype S] (q : S → ℝ) : Prop :=
  (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1

def IsAct {S X : Type*} [Fintype X] (f : S → X → ℝ) : Prop :=
  ∀ s, IsLottery (f s)

noncomputable def expectedUtility {X : Type*} [Fintype X] (u : X → ℝ) (p : X → ℝ) : ℝ :=
  ∑ x, p x * u x

noncomputable def subjectiveEU {S X : Type*} [Fintype S] [Fintype X]
    (u : X → ℝ) (f : S → X → ℝ) (q : S → ℝ) : ℝ :=
  ∑ s, q s * expectedUtility u (f s)

abbrev menuMeasurableSpace {S X : Type*} (H : MeasurableSpace (S → X → ℝ))
    (F : Set (S → X → ℝ)) : MeasurableSpace (S → X → ℝ) :=
  MeasurableSpace.generateFrom ({E | @MeasurableSet _ H E} ∪ {F})

structure RandomChoiceRule (S X : Type*) (H : MeasurableSpace (S → X → ℝ)) where
  choice : (F : Set (S → X → ℝ)) → @Measure _ (menuMeasurableSpace H F)

def IsRandomChoiceRule {S X : Type*} [Fintype S] [Fintype X]
    {H : MeasurableSpace (S → X → ℝ)} (ρ : RandomChoiceRule S X H) : Prop :=
  ∀ F : Set (S → X → ℝ), F.Finite → F.Nonempty →
    (∀ f ∈ F, IsAct f) → letI := menuMeasurableSpace H F;
      IsProbabilityMeasure (ρ.choice F) ∧ (ρ.choice F) F = 1

def IsRegular {S X : Type*} [Fintype S] [Fintype X]
    (μ : Measure (S → ℝ)) (u : X → ℝ) : Prop :=
  ∀ f g, IsAct f → IsAct g →
    μ {q | IsBelief q ∧ subjectiveEU u f q = subjectiveEU u g q} = 0 ∨
    μ {q | IsBelief q ∧ subjectiveEU u f q = subjectiveEU u g q} = 1

def IsRepresented {S X : Type*} [Fintype S] [Fintype X]
    {H : MeasurableSpace (S → X → ℝ)}
    (ρ : RandomChoiceRule S X H) (μ : Measure (S → ℝ)) (u : X → ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ {q | ¬ IsBelief q} = 0 ∧
  (∃ p q, IsLottery p ∧ IsLottery q ∧ expectedUtility u p ≠ expectedUtility u q) ∧
  IsRegular μ u ∧
  ∀ F f, F.Finite → F.Nonempty → (∀ g ∈ F, IsAct g) → f ∈ F →
    letI := menuMeasurableSpace H F;
    ρ.choice F {f} = μ {q | IsBelief q ∧ ∀ g ∈ F, subjectiveEU u g q ≤ subjectiveEU u f q}

/-- **Binary random choices identify private information** (J. Lu, *Random choice and private
information*, Econometrica 84(6) (2016), Theorem 1). Let `S` be a finite set of states, `X` a
finite set of prizes, acts `f : S → X → ℝ` with each `f s` a lottery, menus finite nonempty sets
of acts, background σ-algebra `H` on acts, and for each menu `F` the σ-algebra `H_F` generated
by `H` and `F`. Random choice rules `ρ`, `τ` assign to each menu `F` a probability measure on
`H_F` with `ρ_F(F) = 1`, represented by `(μ, u)` and `(ν, v)` (nonconstant affine utilities,
regular signal distributions, choice probabilities given by the representing formula with outer
measures for singletons). Then the following are equivalent: (1) binary choice probabilities
agree, `ρ_{f,g}(f) = τ_{f,g}(f)` for all acts `f, g`; (2) the rules agree on all menus,
`ρ_F = τ_F` for every menu `F`; (3) the signal distributions coincide and the utilities
coincide up to a positive affine transformation, `μ = ν` and `u = α v + β` for some `α > 0`,
`β ∈ ℝ`.

Formalization notes. Affine `u : ΔX → ℝ` is identified with its Bernoulli utility `X → ℝ`
(values on degenerate lotteries); expected utility is `∑ x, p x * u x`, subjective expected
utility `∑ s, q s * E[u(f s)]`. The background σ-algebra `H` is an arbitrary `MeasurableSpace`
parameter, and each `ρ_F` is a measure for
`MeasurableSpace.generateFrom ({E | MeasurableSet[H] E} ∪ {F})`; Mathlib measures applied to
arbitrary sets give the outer measure, which is the page's convention for nonmeasurable `G`, so
tied acts that `H` does not separate can both have outer probability `1`. Signal distributions
are probability measures on `S → ℝ` supported on beliefs. Finiteness is `Fintype`;
nonemptiness of menus is explicit, as the source requires `ρ_F(F) = 1`.

Source: J. Lu, "Random choice and private information", Econometrica 84(6) (2016), 1983–2027,
https://doi.org/10.3982/ECTA12821, Section 2 and Theorem 1. -/
theorem_wanted binaryRandomChoice_identification {S X : Type*} [Fintype S] [Fintype X]
    {H : MeasurableSpace (S → X → ℝ)}
    {ρ τ : RandomChoiceRule S X H} {μ ν : Measure (S → ℝ)} {u v : X → ℝ}
    (hρ : IsRandomChoiceRule ρ) (hτ : IsRandomChoiceRule τ)
    (hρrep : IsRepresented ρ μ u) (hτrep : IsRepresented τ ν v) :
    ((∀ f g, IsAct f → IsAct g →
        (letI := menuMeasurableSpace H {f, g}; ρ.choice {f, g} {f} = τ.choice {f, g} {f})) ↔
      ∀ F, F.Finite → F.Nonempty → (∀ f ∈ F, IsAct f) → ρ.choice F = τ.choice F) ∧
    ((∀ F, F.Finite → F.Nonempty → (∀ f ∈ F, IsAct f) → ρ.choice F = τ.choice F) ↔
      (μ = ν ∧ ∃ α β : ℝ, 0 < α ∧ ∀ x, u x = α * v x + β))

end WantedExt.Economics
