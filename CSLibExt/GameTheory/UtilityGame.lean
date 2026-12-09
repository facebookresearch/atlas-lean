/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import MathlibExt.GameTheory.StrategicGame

/-!
# Valid and basic utility games

Each player chooses one element from its finite strategy set. Social value is a function of
which elements are chosen, regardless of who chose them or how many players chose each one.
Dropping a player removes its *choice*, not an element also chosen by another player.

A valid utility game has submodular social value on the union of all players' action sets,
pays the players no more in total than the social value, and pays each player at least its
marginal contribution. A basic utility game is valid and pays precisely the marginal
contribution. Monotonicity on the same union is a separate condition.

## References

* E. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method",
  in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3, pp. 504–505.
* A. Vetta, "Nash equilibria in competitive societies, with applications to facility location,
  traffic routing and auctions", FOCS 2002, §2.3, equations (1)–(2). Here selections and payoffs
  are pure, and an omitted player contributes no selected element.
-/

@[expose] public section

namespace Cslib.GameTheory

open Finset MathlibExt.GameTheory

/-- A strategic game whose pure actions are elements of finite subsets of a common ground
set, equipped with a social value on finite subsets of that ground set. -/
structure UtilityGame (ι A : Type*) where
  /-- The available actions for each player. -/
  actions : ι → Finset A
  /-- The underlying strategic game, with its payoffs and nonempty strategy sets. -/
  toStrategicGame : StrategicGame ι (fun i => {a : A // a ∈ actions i})
  /-- The social value of a set of chosen elements. -/
  socialValue : Finset A → ℝ

namespace UtilityGame

variable {ι A : Type*} (G : UtilityGame ι A)

/-- A profile chooses one available element for each player. -/
abbrev Profile := ∀ i, {a : A // a ∈ G.actions i}

/-- The ground elements that occur in at least one player's action set. -/
abbrev Available := {a : A // ∃ i, a ∈ G.actions i}

/-- Social value restricted to finite sets of elements available to at least one player. -/
def availableValue (s : Finset G.Available) : ℝ :=
  G.socialValue (s.map ⟨Subtype.val, Subtype.val_injective⟩)

/-- A game is monotone if social value never falls when a set of available elements grows. -/
def IsMonotone : Prop := Monotone G.availableValue

variable [Fintype ι] [DecidableEq A]

/-- The set of elements selected in a profile, with duplicate elements counted only once. -/
def chosen (s : G.Profile) : Finset A := univ.image fun i => (s i).val

/-- The social value produced by the selected elements in a profile. -/
def profileValue (s : G.Profile) : ℝ := G.socialValue (G.chosen s)

variable [DecidableEq ι]

/-- The elements selected by the other players. This retains an element selected by both
`i` and another player. -/
def chosenWithout (s : G.Profile) (i : ι) : Finset A :=
  (univ.erase i).image fun j => (s j).val

/-- Changing a player's own choice leaves the set selected by the other players unchanged. -/
@[simp] theorem chosenWithout_update (s : G.Profile) (i : ι) (a : {a : A // a ∈ G.actions i}) :
    G.chosenWithout (Function.update s i a) i = G.chosenWithout s i := by
  unfold chosenWithout
  apply Finset.image_congr
  intro j hj
  exact congrArg Subtype.val (Function.update_of_ne (Finset.ne_of_mem_erase hj) a s)

/-- The contribution of `i` to the profile's social value, computed by omitting `i` only. -/
def marginalValue (s : G.Profile) (i : ι) : ℝ :=
  G.profileValue s - G.socialValue (G.chosenWithout s i)

/-- A valid game has diminishing returns on available elements, bounds total payoffs by
social value, and gives players at least their marginal contributions at every profile. -/
structure IsValid : Prop where
  /-- Social value has diminishing returns on the union of the players' action sets. -/
  submodular : Cslib.Algorithms.Lean.MaxNTimesCoverage.IsSubmodular G.availableValue
  /-- The total payoff is at most the profile's social value. -/
  sum_payoff_le (s : G.Profile) : ∑ i, G.toStrategicGame.payoff i s ≤ G.profileValue s
  /-- Every player's payoff is at least the value it adds. -/
  marginal_le_payoff (s : G.Profile) (i : ι) : G.marginalValue s i ≤ G.toStrategicGame.payoff i s

/-- A basic utility game is valid and pays each player exactly its marginal contribution. -/
structure IsBasic : Prop where
  /-- A basic utility game satisfies all three validity conditions. -/
  toIsValid : G.IsValid
  /-- Each player's payoff is the value it adds to the other players' choices. -/
  payoff_eq_marginal (s : G.Profile) (i : ι) : G.toStrategicGame.payoff i s = G.marginalValue s i

end UtilityGame
end Cslib.GameTheory
