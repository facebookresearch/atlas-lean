/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Strategy-proofness and implementation

Statements of Gibbard's random dictatorship theorem, the Muller–Satterthwaite theorem,
Maskin's Nash implementation theorem and Hurwicz's impossibility theorem for strategy-proof
exchange. Agents are `Fin n` and preferences are relations `A → A → Prop`.
-/

@[expose] public section

namespace WantedExt.GameTheory.StrategyProofnessImplementationWanted

universe u

/-- **Ordering.** A relation `R` on `A` is an ordering if it is complete (`R a b ∨ R b a`) and
transitive (`R a b → R b c → R a c`).

Source: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076. -/
public def IsOrdering {A : Type*} (R : A → A → Prop) : Prop :=
  (∀ a b, R a b ∨ R b a) ∧ ∀ a b c, R a b → R b c → R a c

/-- **Strict part of a relation.** `StrictPart R a b ↔ R a b ∧ ¬ R b a`.

Source: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076. -/
public def StrictPart {A : Type*} (R : A → A → Prop) (a b : A) : Prop :=
  R a b ∧ ¬ R b a

/-- **Strict linear order.** A strict preference `P` on `A` is a linear order if it is
irreflexive, transitive and total on distinct alternatives (`a ≠ b → P a b ∨ P b a`).

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public def IsStrictLinearOrder {A : Type*} (P : A → A → Prop) : Prop :=
  (∀ a, ¬ P a a) ∧ (∀ a b c, P a b → P b c → P a c) ∧ ∀ a b, a ≠ b → P a b ∨ P b a

/-- **Strict preference profile.** A profile `P : Fin n → A → A → Prop` lies in `𝓛(A)ⁿ` if
every `P i` is a strict linear order.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public def IsStrictProfile {A : Type*} {n : ℕ} (P : Fin n → A → A → Prop) : Prop :=
  ∀ i, IsStrictLinearOrder (P i)

/-- **Top alternative.** `a` is the top alternative `t(P)` of `P` if `P a b` for every `b ≠ a`.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public def IsTopOf {A : Type*} (P : A → A → Prop) (a : A) : Prop :=
  ∀ b, b ≠ a → P a b

/-- **Decision scheme.** `d` assigns to every strict profile `P` a probability distribution
on the finite set `A`: `d P a ≥ 0` for every `a` and `∑ a, d P a = 1`.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public def IsDecisionScheme {A : Type*} [Fintype A] {n : ℕ}
    (d : (Fin n → A → A → Prop) → A → ℝ) : Prop :=
  ∀ P, IsStrictProfile P → (∀ a, 0 ≤ d P a) ∧ ∑ a, d P a = 1

open scoped Classical in
/-- **Stochastic-dominance strategy-proofness.** For every agent `i`, strict profile `P`,
strict report `P'ᵢ` and alternative `a`, with `U(a, Pᵢ) = {b | b Pᵢ a} ∪ {a}`,
`∑ b ∈ U(a, Pᵢ), d (P'ᵢ, P₋ᵢ) b ≤ ∑ b ∈ U(a, Pᵢ), d P b`.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public def IsSDStrategyProof {A : Type*} [Fintype A] {n : ℕ}
    (d : (Fin n → A → A → Prop) → A → ℝ) : Prop :=
  ∀ (P : Fin n → A → A → Prop) (i : Fin n) (Q : A → A → Prop), IsStrictProfile P →
    IsStrictLinearOrder Q → ∀ a : A,
      ∑ b ∈ Finset.univ.filter (fun b => P i b a ∨ b = a), d (Function.update P i Q) b ≤
        ∑ b ∈ Finset.univ.filter (fun b => P i b a ∨ b = a), d P b

/-- **Ex post efficiency.** `d P a = 0` whenever some `b` satisfies `b Pᵢ a` for every `i`.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public def IsExPostEfficient {A : Type*} {n : ℕ} (d : (Fin n → A → A → Prop) → A → ℝ) :
    Prop :=
  ∀ P, IsStrictProfile P → ∀ a, (∃ b, ∀ i, P i b a) → d P a = 0

open scoped Classical in
/-- **Random dictatorship.** There are weights `λᵢ ≥ 0` with `∑ i, λᵢ = 1` such that
`d P a = ∑ {i | t(Pᵢ) = a}, λᵢ` for every strict profile `P` and alternative `a`.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public def IsRandomDictatorship {A : Type*} {n : ℕ} (d : (Fin n → A → A → Prop) → A → ℝ) :
    Prop :=
  ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ P, IsStrictProfile P → ∀ a,
    d P a = ∑ i ∈ Finset.univ.filter (fun i => IsTopOf (P i) a), w i

/-- **Gibbard's random dictatorship theorem.** Let `A` be finite with at least three
alternatives, `n ≥ 1`, and `d` a decision scheme on strict profiles. Then `d` is strategy-proof
in the stochastic dominance sense and ex post efficient if and only if it is a random
dictatorship: `d P a = ∑ {i | t(Pᵢ) = a}, λᵢ` for fixed weights `λᵢ ≥ 0` summing to `1`.

Source: Allan Gibbard, *Manipulation of Schemes that Mix Voting with Chance*, Econometrica
45(3):665–681, 1977, https://doi.org/10.2307/1911681. -/
public theorem_wanted gibbard_random_dictatorship {A : Type*} [Fintype A] {n : ℕ}
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hn : 1 ≤ n)
    (d : (Fin n → A → A → Prop) → A → ℝ) (hd : IsDecisionScheme d) :
    IsSDStrategyProof d ∧ IsExPostEfficient d ↔ IsRandomDictatorship d

/-- **Onto social choice function.** Every alternative is chosen at some strict profile.

Source: Eitan Muller and Mark A. Satterthwaite, *The equivalence of strong positive association
and strategy-proofness*, Journal of Economic Theory 14(2):412–418, 1977,
https://doi.org/10.1016/0022-0531(77)90140-5. -/
public def IsOntoSCF {A : Type*} {n : ℕ} (f : (Fin n → A → A → Prop) → A) : Prop :=
  ∀ a, ∃ P, IsStrictProfile P ∧ f P = a

/-- **Maskin monotonicity on strict profiles.** If `f P = a` and, for every agent `i`, the
lower contour set `L(a, Pᵢ) = {b | b = a ∨ a Pᵢ b}` is contained in `L(a, P'ᵢ)`, then
`f P' = a` (strong positive association).

Source: Eitan Muller and Mark A. Satterthwaite, *The equivalence of strong positive association
and strategy-proofness*, Journal of Economic Theory 14(2):412–418, 1977,
https://doi.org/10.1016/0022-0531(77)90140-5. -/
public def IsMaskinMonotonicSCF {A : Type*} {n : ℕ} (f : (Fin n → A → A → Prop) → A) :
    Prop :=
  ∀ P P' : Fin n → A → A → Prop, IsStrictProfile P → IsStrictProfile P' →
    (∀ i b, (b = f P ∨ P i (f P) b) → b = f P ∨ P' i (f P) b) → f P' = f P

/-- **Dictatorial social choice function.** There is an agent `d` such that `f P` is the top
alternative of `P d` for every strict profile `P`.

Source: Eitan Muller and Mark A. Satterthwaite, *The equivalence of strong positive association
and strategy-proofness*, Journal of Economic Theory 14(2):412–418, 1977,
https://doi.org/10.1016/0022-0531(77)90140-5. -/
public def IsDictatorialSCF {A : Type*} {n : ℕ} (f : (Fin n → A → A → Prop) → A) : Prop :=
  ∃ d : Fin n, ∀ P, IsStrictProfile P → IsTopOf (P d) (f P)

/-- **Muller–Satterthwaite theorem.** Let `A` be finite with at least three alternatives and
`n ≥ 1`. A social choice function on strict profiles is onto and Maskin monotonic if and only
if it is dictatorial.

Source: Eitan Muller and Mark A. Satterthwaite, *The equivalence of strong positive association
and strategy-proofness*, Journal of Economic Theory 14(2):412–418, 1977,
https://doi.org/10.1016/0022-0531(77)90140-5. -/
public theorem_wanted muller_satterthwaite {A : Type*} [Finite A] {n : ℕ}
    (hA : ∃ a b c : A, a ≠ b ∧ a ≠ c ∧ b ≠ c) (hn : 1 ≤ n)
    (f : (Fin n → A → A → Prop) → A) :
    IsOntoSCF f ∧ IsMaskinMonotonicSCF f ↔ IsDictatorialSCF f

/-- **Nash equilibrium of a mechanism.** For a mechanism with message sets `M i` and outcome
function `g`, `m` is a Nash equilibrium at `R` if `g m Rᵢ g (m'ᵢ, m₋ᵢ)` for every agent `i`
and every `m'ᵢ ∈ M i`.

Source: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076. -/
public def IsNashEquilibrium {A : Type*} {n : ℕ} {M : Fin n → Type*}
    (g : ((i : Fin n) → M i) → A) (R : Fin n → A → A → Prop) (m : (i : Fin n) → M i) :
    Prop :=
  ∀ (i : Fin n) (m' : M i), R i (g m) (g (Function.update m i m'))

/-- **Nash implementability.** Some mechanism with nonempty message sets and outcome function
`g` satisfies `g(NE(R)) = F R` for every profile `R` in the domain `D`.

Source: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076. -/
public def IsNashImplementable {A : Type u} {n : ℕ} (D : Set (Fin n → A → A → Prop))
    (F : (Fin n → A → A → Prop) → Set A) : Prop :=
  ∃ (M : Fin n → Type u) (g : ((i : Fin n) → M i) → A), (∀ i, Nonempty (M i)) ∧
    ∀ R ∈ D, g '' {m | IsNashEquilibrium g R m} = F R

/-- **Maskin monotonicity.** For `R, R' ∈ D` and `a ∈ F R`, if `a Rᵢ b → a R'ᵢ b` for every
agent `i` and alternative `b` (no lower contour set of `a` shrinks), then `a ∈ F R'`.

Source: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076. -/
public def IsMaskinMonotonic {A : Type*} {n : ℕ} (D : Set (Fin n → A → A → Prop))
    (F : (Fin n → A → A → Prop) → Set A) : Prop :=
  ∀ R ∈ D, ∀ R' ∈ D, ∀ a ∈ F R, (∀ i b, R i a b → R' i a b) → a ∈ F R'

/-- **No veto power.** If `R ∈ D` and `a` is top-ranked by every agent other than some `i`
(`a Rⱼ b` for all `b` and all `j ≠ i`), then `a ∈ F R`.

Source: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076. -/
public def HasNoVetoPower {A : Type*} {n : ℕ} (D : Set (Fin n → A → A → Prop))
    (F : (Fin n → A → A → Prop) → Set A) : Prop :=
  ∀ R ∈ D, ∀ (a : A) (i : Fin n), (∀ j, j ≠ i → ∀ b, R j a b) → a ∈ F R

/-- **Maskin's Nash implementation theorem.** Let `A` be a nonempty set of alternatives, `D` a
domain of profiles of orderings and `F` a social choice correspondence with nonempty values on
`D`. If `F` is Nash implementable, then `F` is Maskin monotonic; if `n ≥ 3` and `F` is Maskin
monotonic and satisfies no veto power, then `F` is Nash implementable.

Sources: Eric Maskin, *Nash Equilibrium and Welfare Optimality*, The Review of Economic Studies
66(1):23–38, 1999, https://doi.org/10.1111/1467-937x.00076; Eric Maskin and Tomas Sjöström,
*Implementation Theory*, Handbook of Social Choice and Welfare, Vol. 1, Ch. 5, 2002,
https://doi.org/10.1016/s1574-0110(02)80009-1. -/
public theorem_wanted maskin_nash_implementation {A : Type u} [Nonempty A] {n : ℕ}
    (D : Set (Fin n → A → A → Prop)) (hD : ∀ R ∈ D, ∀ i, IsOrdering (R i))
    (F : (Fin n → A → A → Prop) → Set A) (hF : ∀ R ∈ D, (F R).Nonempty) :
    (IsNashImplementable D F → IsMaskinMonotonic D F) ∧
      (3 ≤ n → IsMaskinMonotonic D F → HasNoVetoPower D F → IsNashImplementable D F)

/-- **Classical preference on `ℝ²₊`.** A relation `R` on bundles `x : Fin 2 → ℝ` is classical
if on the nonnegative orthant it is complete, transitive, continuous (its upper and lower
contour sets in `ℝ²₊` are closed), strictly monotone (`0 ≤ y ≤ x`, `x ≠ y` give `x` strictly
preferred to `y`) and strictly convex (`R x y`, `x ≠ y`, `0 < t < 1` give `t • x + (1 - t) • y`
strictly preferred to `y`).

Source: Lin Zhou, *Inefficiency of strategy-proof allocation mechanisms in pure exchange
economies*, Social Choice and Welfare 8(3):247–254, 1991, https://doi.org/10.1007/bf00177662. -/
public def IsClassicalPreference (R : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) : Prop :=
  (∀ x y, 0 ≤ x → 0 ≤ y → R x y ∨ R y x) ∧
  (∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → R x y → R y z → R x z) ∧
  (∀ y, 0 ≤ y → IsClosed {x : Fin 2 → ℝ | 0 ≤ x ∧ R x y} ∧
    IsClosed {x : Fin 2 → ℝ | 0 ≤ x ∧ R y x}) ∧
  (∀ x y, 0 ≤ y → y ≤ x → x ≠ y → StrictPart R x y) ∧
  (∀ x y, 0 ≤ x → 0 ≤ y → x ≠ y → R x y → ∀ t : ℝ, 0 < t → t < 1 →
    StrictPart R (t • x + (1 - t) • y) y)

/-- **Feasible allocation.** With endowments `ω 0, ω 1 ∈ ℝ²`, an allocation `z` is feasible if
`z 0, z 1 ≥ 0` and `z 0 + z 1 = ω 0 + ω 1`.

Source: Lin Zhou, *Inefficiency of strategy-proof allocation mechanisms in pure exchange
economies*, Social Choice and Welfare 8(3):247–254, 1991, https://doi.org/10.1007/bf00177662. -/
public def IsFeasibleAllocation (ω z : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ i, 0 ≤ z i) ∧ z 0 + z 1 = ω 0 + ω 1

/-- **Strategy-proof, efficient, individually rational allocation rule on a domain.** For
every profile `R` with both preferences in the domain `D`, `φ R` is feasible, and `φ` is
strategy-proof (`φ R i Rᵢ φ (R'ᵢ, R₋ᵢ) i` for every `R'ᵢ ∈ D`), Pareto efficient (no feasible
`z` with `z i Rᵢ φ R i` for both agents, strictly for one) and individually rational
(`φ R i Rᵢ ω i`).

Sources: Lin Zhou, *Inefficiency of strategy-proof allocation mechanisms in pure exchange
economies*, Social Choice and Welfare 8(3):247–254, 1991, https://doi.org/10.1007/bf00177662;
Salvador Barberà, *An introduction to strategy-proof social choice functions*, Social Choice
and Welfare 18(4):619–653, 2001, https://doi.org/10.1007/s003550100151. -/
public def IsSPEfficientIRRule (D : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop))
    (ω : Fin 2 → Fin 2 → ℝ)
    (φ : (Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) → Fin 2 → Fin 2 → ℝ) : Prop :=
  ∀ R : Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop, (∀ i, R i ∈ D) →
    IsFeasibleAllocation ω (φ R) ∧
    (∀ i, ∀ Q ∈ D, R i (φ R i) (φ (Function.update R i Q) i)) ∧
    (¬ ∃ z, IsFeasibleAllocation ω z ∧ (∀ i, R i (z i) (φ R i)) ∧
      ∃ i, StrictPart (R i) (z i) (φ R i)) ∧
    ∀ i, R i (φ R i) (ω i)

/-- **Hurwicz's impossibility theorem for strategy-proof exchange.** In the exchange economy
with two agents, two goods and endowments `ω i ∈ ℝ²₊₊`, let `D` be any domain of individual
preferences that contains every classical preference (for instance the classical preferences
themselves). No allocation rule on profiles from `D` is simultaneously strategy-proof, Pareto
efficient and individually rational.

Sources: Leonid Hurwicz, *On Informationally Decentralized Systems*, in Decision and
Organization, North-Holland, 1972; Lin Zhou, *Inefficiency of strategy-proof allocation
mechanisms in pure exchange economies*, Social Choice and Welfare 8(3):247–254, 1991,
https://doi.org/10.1007/bf00177662; Shigehiro Serizawa, *Inefficiency of Strategy-Proof Rules
for Pure Exchange Economies*, Journal of Economic Theory 106(2):219–241, 2002,
https://doi.org/10.1006/jeth.2002.2940. -/
public theorem_wanted hurwicz_strategyproof_exchange_impossibility
    (ω : Fin 2 → Fin 2 → ℝ) (hω : ∀ i j, 0 < ω i j)
    (D : Set ((Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop))
    (hD : ∀ R, IsClassicalPreference R → R ∈ D) :
    ¬ ∃ φ : (Fin 2 → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop) → Fin 2 → Fin 2 → ℝ,
      IsSPEfficientIRRule D ω φ

end WantedExt.GameTheory.StrategyProofnessImplementationWanted

end
