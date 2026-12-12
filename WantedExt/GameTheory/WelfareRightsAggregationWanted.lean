/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Welfare and rights aggregation

Statements of Sen's impossibility of a Paretian liberal, Harsanyi's utilitarian aggregation
theorem, and the d'Aspremont–Gevers and Roberts welfarism theorems. Individuals are `Fin n`,
preference relations are `X → X → Prop`, and a utility profile is `u : X → Fin n → ℝ`.
-/

@[expose] public section

namespace WantedExt.GameTheory.WelfareRightsAggregationWanted

/-- **Ordering.** A relation `R` on `X` is an ordering if it is complete (`R x y ∨ R y x` for
all `x, y`) and transitive (`R x y → R y z → R x z`).

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614. -/
public def IsOrdering {X : Type*} (R : X → X → Prop) : Prop :=
  (∀ x y, R x y ∨ R y x) ∧ ∀ x y z, R x y → R y z → R x z

/-- **Strict part of a relation.** The strict part `P` of `R` is `x P y ↔ R x y ∧ ¬ R y x`.

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614. -/
public def StrictPart {X : Type*} (R : X → X → Prop) (x y : X) : Prop :=
  R x y ∧ ¬ R y x

/-- **Social decision function.** A rule `f` on the unrestricted domain of profiles of
orderings is a social decision function if for every profile `R` of orderings, `f R` is
reflexive and complete and its strict part is acyclic: no `x` with `x P x` in the transitive
closure of the strict part `P` of `f R` (equivalently, no cycle `x₁ P x₂ P ⋯ P xₖ P x₁`).

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614. -/
public def IsSocialDecisionFunction {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∀ R : Fin n → X → X → Prop, (∀ i, IsOrdering (R i)) →
    (∀ x, f R x x) ∧ (∀ x y, f R x y ∨ f R y x) ∧
      ∀ x, ¬ Relation.TransGen (StrictPart (f R)) x x

/-- **Weak Pareto principle for social decision functions.** For every profile `R` of
orderings, if `x Pᵢ y` for every individual `i`, then `x P y` for the strict part `P` of `f R`.

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614. -/
public def SatisfiesWeakParetoSDF {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∀ R : Fin n → X → X → Prop, (∀ i, IsOrdering (R i)) →
    ∀ x y, (∀ i, StrictPart (R i) x y) → StrictPart (f R) x y

/-- **Decisiveness over a pair.** Individual `i` is decisive over the pair `{x, y}` of distinct
alternatives if for every profile `R` of orderings, `x Pᵢ y` implies `x P y` and `y Pᵢ x`
implies `y P x`, where `P` is the strict part of `f R`.

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614. -/
public def IsDecisiveOver {X : Type*} {n : ℕ} (f : (Fin n → X → X → Prop) → X → X → Prop)
    (i : Fin n) (x y : X) : Prop :=
  x ≠ y ∧ ∀ R : Fin n → X → X → Prop, (∀ j, IsOrdering (R j)) →
    (StrictPart (R i) x y → StrictPart (f R) x y) ∧
      (StrictPart (R i) y x → StrictPart (f R) y x)

/-- **Minimal liberalism.** There are distinct individuals `j, k` and pairs `{x, y}` and
`{z, w}` of distinct alternatives such that `j` is decisive over `{x, y}` and `k` is decisive
over `{z, w}`.

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614. -/
public def SatisfiesMinimalLiberalism {X : Type*} {n : ℕ}
    (f : (Fin n → X → X → Prop) → X → X → Prop) : Prop :=
  ∃ j k : Fin n, j ≠ k ∧ ∃ x y z w : X, IsDecisiveOver f j x y ∧ IsDecisiveOver f k z w

/-- **Sen's impossibility of a Paretian liberal.** Let `n ≥ 2` and let `X` have at least
three alternatives. There is no social decision function on the unrestricted domain of
profiles of orderings that satisfies both the weak Pareto principle and minimal liberalism.

Source: Amartya Sen, *The Impossibility of a Paretian Liberal*, Journal of Political Economy
78(1):152–157, 1970, https://doi.org/10.1086/259614. -/
public theorem_wanted sen_impossibility_paretian_liberal {X : Type*} {n : ℕ} (hn : 2 ≤ n)
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ¬ ∃ f : (Fin n → X → X → Prop) → X → X → Prop,
      IsSocialDecisionFunction f ∧ SatisfiesWeakParetoSDF f ∧ SatisfiesMinimalLiberalism f

/-- **Lotteries.** For a finite set `C` of outcomes, the lotteries on `C` are the functions
`p : C → ℝ` with `p c ≥ 0` for every `c` and `∑ c, p c = 1`.

Source: John C. Harsanyi, *Cardinal Welfare, Individualistic Ethics, and Interpersonal
Comparisons of Utility*, Journal of Political Economy 63(4):309–321, 1955,
https://doi.org/10.1086/257678. -/
public def lotteries (C : Type*) [Fintype C] : Set (C → ℝ) :=
  {p | (∀ c, 0 ≤ p c) ∧ ∑ c, p c = 1}

/-- **Expected utility.** The expected utility of the lottery `p` under the von
Neumann–Morgenstern utility `u : C → ℝ` is `U(p) = ∑ c, p c * u c`.

Source: John C. Harsanyi, *Cardinal Welfare, Individualistic Ethics, and Interpersonal
Comparisons of Utility*, Journal of Political Economy 63(4):309–321, 1955,
https://doi.org/10.1086/257678. -/
public def expectedUtility {C : Type*} [Fintype C] (u p : C → ℝ) : ℝ :=
  ∑ c, p c * u c

/-- **Harsanyi's utilitarian aggregation theorem.** Let `C` be a finite set of outcomes, and
let the social preference and the preferences of individuals `1, …, n` on lotteries be
represented by the expected utilities `U₀(p) = ∑ c, p c * u₀ c` and
`Uᵢ(p) = ∑ c, p c * uᵢ c`. Suppose Pareto indifference: for lotteries `p, q`, if
`Uᵢ(p) = Uᵢ(q)` for every `i`, then `U₀(p) = U₀(q)`. Then:

1. there are reals `a₁, …, aₙ, b` with `U₀(p) = ∑ i, aᵢ * Uᵢ(p) + b` for every lottery `p`;
2. if moreover `Uᵢ(q) ≤ Uᵢ(p)` for every `i` implies `U₀(q) ≤ U₀(p)`, the weights can be
   chosen with every `aᵢ ≥ 0`;
3. if in addition strong Pareto holds (`Uᵢ(q) ≤ Uᵢ(p)` for every `i` and `Uⱼ(q) < Uⱼ(p)` for
   some `j` imply `U₀(q) < U₀(p)`), the weights can be chosen with every `aᵢ > 0`.

Source: John C. Harsanyi, *Cardinal Welfare, Individualistic Ethics, and Interpersonal
Comparisons of Utility*, Journal of Political Economy 63(4):309–321, 1955,
https://doi.org/10.1086/257678. -/
public theorem_wanted harsanyi_utilitarian_aggregation {C : Type*} [Fintype C] {n : ℕ}
    (u₀ : C → ℝ) (u : Fin n → C → ℝ)
    (hIndiff : ∀ p ∈ lotteries C, ∀ q ∈ lotteries C,
      (∀ i, expectedUtility (u i) p = expectedUtility (u i) q) →
        expectedUtility u₀ p = expectedUtility u₀ q) :
    (∃ (a : Fin n → ℝ) (b : ℝ), ∀ p ∈ lotteries C,
        expectedUtility u₀ p = ∑ i, a i * expectedUtility (u i) p + b) ∧
    ((∀ p ∈ lotteries C, ∀ q ∈ lotteries C,
        (∀ i, expectedUtility (u i) q ≤ expectedUtility (u i) p) →
          expectedUtility u₀ q ≤ expectedUtility u₀ p) →
      ∃ (a : Fin n → ℝ) (b : ℝ), (∀ i, 0 ≤ a i) ∧ ∀ p ∈ lotteries C,
        expectedUtility u₀ p = ∑ i, a i * expectedUtility (u i) p + b) ∧
    ((∀ p ∈ lotteries C, ∀ q ∈ lotteries C,
        (∀ i, expectedUtility (u i) q ≤ expectedUtility (u i) p) →
          expectedUtility u₀ q ≤ expectedUtility u₀ p) →
      (∀ p ∈ lotteries C, ∀ q ∈ lotteries C,
        (∀ i, expectedUtility (u i) q ≤ expectedUtility (u i) p) →
          (∃ j, expectedUtility (u j) q < expectedUtility (u j) p) →
            expectedUtility u₀ q < expectedUtility u₀ p) →
      ∃ (a : Fin n → ℝ) (b : ℝ), (∀ i, 0 < a i) ∧ ∀ p ∈ lotteries C,
        expectedUtility u₀ p = ∑ i, a i * expectedUtility (u i) p + b)

/-- **Social welfare functional.** A map `F` from utility profiles `u : X → Fin n → ℝ` to
relations on `X`, defined on the unrestricted domain, is a social welfare functional if
`F u` is an ordering for every `u`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def IsSocialWelfareFunctional {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ u, IsOrdering (F u)

/-- **Independence of irrelevant alternatives.** If `u x = u' x` and `u y = u' y`, then
`F u x y ↔ F u' x y`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def SatisfiesIIA {X : Type*} {n : ℕ} (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u u' : X → Fin n → ℝ) (x y : X), u x = u' x → u y = u' y → (F u x y ↔ F u' x y)

/-- **Pareto indifference.** If `u x = u y`, then `x` and `y` are socially indifferent:
`F u x y ∧ F u y x`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def SatisfiesParetoIndifference {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X), u x = u y → F u x y ∧ F u y x

/-- **Weak Pareto.** If `uᵢ(x) > uᵢ(y)` for every `i`, then `x` is strictly socially preferred
to `y`.

Source: Kevin W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, The Review
of Economic Studies 47(2):421–439, 1980, https://doi.org/10.2307/2297002. -/
public def SatisfiesWeakPareto {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X), (∀ i, u y i < u x i) → StrictPart (F u) x y

/-- **Strong Pareto.** If `uᵢ(x) ≥ uᵢ(y)` for every `i`, then `F u x y`; if moreover
`uⱼ(x) > uⱼ(y)` for some `j`, then `x` is strictly socially preferred to `y`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def SatisfiesStrongPareto {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X), (∀ i, u y i ≤ u x i) →
    F u x y ∧ ((∃ j, u y j < u x j) → StrictPart (F u) x y)

/-- **Anonymity.** For every permutation `σ` of the individuals, the profile `uᵢ^σ = u_{σ i}`
has the same social ordering as `u`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def SatisfiesAnonymity {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (u : X → Fin n → ℝ), F (fun x i => u x (σ i)) = F u

/-- **Continuity.** For every profile `u` and distinct `x, y`, the sets of `v ∈ ℝⁿ` such that
`x R y`, respectively `y R x`, for the social ordering `R` of the profile that agrees with `u`
off `x` and takes the value `v` at `x`, are closed.

Source: Kevin W. S. Roberts, *Interpersonal Comparability and Social Choice Theory*, The Review
of Economic Studies 47(2):421–439, 1980, https://doi.org/10.2307/2297002. -/
public def SatisfiesContinuity {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X), x ≠ y →
    IsClosed {v : Fin n → ℝ | ∀ u' : X → Fin n → ℝ, u' x = v →
      (∀ z, z ≠ x → u' z = u z) → F u' x y} ∧
    IsClosed {v : Fin n → ℝ | ∀ u' : X → Fin n → ℝ, u' x = v →
      (∀ z, z ≠ x → u' z = u z) → F u' y x}

/-- **Hammond equity.** If `j ≠ k`, `uᵢ(x) = uᵢ(y)` for every `i ∉ {j, k}`, and
`u_k(y) < u_k(x) < u_j(x) < u_j(y)`, then `F u x y`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def SatisfiesHammondEquity {X : Type*} {n : ℕ}
    (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X) (j k : Fin n), j ≠ k →
    (∀ i, i ≠ j → i ≠ k → u x i = u y i) → u y k < u x k → u x k < u x j →
      u x j < u y j → F u x y

/-- **Cardinal unit comparability invariance.** For all `a ∈ ℝⁿ` and `b > 0`, the transformed
profile `uᵢ ↦ aᵢ + b * uᵢ` has the same social ordering as `u`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def IsCUCInvariant {X : Type*} {n : ℕ} (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (a : Fin n → ℝ) (b : ℝ), 0 < b → ∀ u : X → Fin n → ℝ, F (fun x i => a i + b * u x i) = F u

/-- **Ordinal level comparability invariance.** For every strictly increasing `φ : ℝ → ℝ`, the
profile `uᵢ ↦ φ ∘ uᵢ` has the same social ordering as `u`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def IsOLCInvariant {X : Type*} {n : ℕ} (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ φ : ℝ → ℝ, StrictMono φ → ∀ u : X → Fin n → ℝ, F (fun x i => φ (u x i)) = F u

/-- **Utilitarian rule.** `F` is utilitarian if `F u x y ↔ ∑ i, uᵢ(y) ≤ ∑ i, uᵢ(x)`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def IsUtilitarian {X : Type*} {n : ℕ} (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X), F u x y ↔ ∑ i, u y i ≤ ∑ i, u x i

/-- **Leximin strict comparison.** Writing `v₍₁₎ ≤ ⋯ ≤ v₍ₙ₎` for the components of `v` in
nondecreasing order (`v ∘ σ` monotone for a permutation `σ`), `v` leximin-beats `w` if there
is `k` with `v₍ᵢ₎ = w₍ᵢ₎` for all `i < k` and `v₍ₖ₎ > w₍ₖ₎`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def LeximinStrict {n : ℕ} (v w : Fin n → ℝ) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), Monotone (fun i => v (σ i)) ∧ Monotone (fun i => w (τ i)) ∧
    ∃ k : Fin n, (∀ i, i < k → v (σ i) = w (τ i)) ∧ w (τ k) < v (σ k)

/-- **Leximin indifference.** `v` and `w` are leximin-indifferent if their components listed
in nondecreasing order agree: `v₍ᵢ₎ = w₍ᵢ₎` for every `i`.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def LeximinIndifferent {n : ℕ} (v w : Fin n → ℝ) : Prop :=
  ∃ σ τ : Equiv.Perm (Fin n), Monotone (fun i => v (σ i)) ∧ Monotone (fun i => w (τ i)) ∧
    ∀ i, v (σ i) = w (τ i)

/-- **Leximin rule.** `F` is leximin if `x` is strictly socially preferred to `y` exactly when
`u x` leximin-beats `u y`, and `x, y` are socially indifferent exactly when `u x` and `u y`
are leximin-indifferent.

Source: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of Collective
Choice*, The Review of Economic Studies 44(2):199–209, 1977, https://doi.org/10.2307/2297061. -/
public def IsLeximin {X : Type*} {n : ℕ} (F : (X → Fin n → ℝ) → X → X → Prop) : Prop :=
  ∀ (u : X → Fin n → ℝ) (x y : X),
    (StrictPart (F u) x y ↔ LeximinStrict (u x) (u y)) ∧
      (F u x y ∧ F u y x ↔ LeximinIndifferent (u x) (u y))

/-- **d'Aspremont–Gevers and Roberts welfarism theorems.** Let `n ≥ 2`, let `X` have at least
three alternatives, and let `F` be a social welfare functional on the unrestricted domain.

1. (Welfarism) Under independence and Pareto indifference there is an ordering `R*` of `ℝⁿ`
   with `F u x y ↔ R* (u x) (u y)` for all `u, x, y`.
2. (d'Aspremont–Gevers) Under independence, strong Pareto, anonymity and cardinal unit
   comparability invariance, `F` is utilitarian.
3. (d'Aspremont–Gevers) Under independence, strong Pareto, anonymity, Hammond equity and
   ordinal level comparability invariance, `F` is leximin.
4. (Roberts) Under independence, weak Pareto, continuity and cardinal unit comparability
   invariance there is a nonzero `λ ∈ ℝⁿ` with all `λᵢ ≥ 0` such that
   `∑ i, λᵢ * uᵢ(x) > ∑ i, λᵢ * uᵢ(y)` implies that `x` is strictly preferred to `y`.

Sources: Claude d'Aspremont and Louis Gevers, *Equity and the Informational Basis of
Collective Choice*, The Review of Economic Studies 44(2):199–209, 1977,
https://doi.org/10.2307/2297061; Kevin W. S. Roberts, *Interpersonal Comparability and Social
Choice Theory*, The Review of Economic Studies 47(2):421–439, 1980,
https://doi.org/10.2307/2297002. -/
public theorem_wanted daspremont_gevers_roberts_welfarism {X : Type*} {n : ℕ} (hn : 2 ≤ n)
    (hX : ∃ a b c : X, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (F : (X → Fin n → ℝ) → X → X → Prop) (hF : IsSocialWelfareFunctional F) :
    (SatisfiesIIA F → SatisfiesParetoIndifference F →
      ∃ Rstar : (Fin n → ℝ) → (Fin n → ℝ) → Prop, IsOrdering Rstar ∧
        ∀ (u : X → Fin n → ℝ) (x y : X), F u x y ↔ Rstar (u x) (u y)) ∧
    (SatisfiesIIA F → SatisfiesStrongPareto F → SatisfiesAnonymity F → IsCUCInvariant F →
      IsUtilitarian F) ∧
    (SatisfiesIIA F → SatisfiesStrongPareto F → SatisfiesAnonymity F →
      SatisfiesHammondEquity F → IsOLCInvariant F → IsLeximin F) ∧
    (SatisfiesIIA F → SatisfiesWeakPareto F → SatisfiesContinuity F → IsCUCInvariant F →
      ∃ w : Fin n → ℝ, w ≠ 0 ∧ (∀ i, 0 ≤ w i) ∧ ∀ (u : X → Fin n → ℝ) (x y : X),
        ∑ i, w i * u y i < ∑ i, w i * u x i → StrictPart (F u) x y)

end WantedExt.GameTheory.WelfareRightsAggregationWanted

end
