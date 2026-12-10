/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.GameTheory.UtilityGame

/-!
# Utility-game predicates on an ambient ground set
-/

@[expose] public section

namespace Cslib.GameTheory

open MathlibExt.GameTheory
open Cslib.Algorithms.Lean.MaxNTimesCoverage (IsSubmodular)

/-- **Utility-game predicates on a ground set.** The three propositions specify validity,
basicness and monotonicity, with the social value tested on all finite subsets of the ground
set, including those containing elements unavailable to any player. The payoff conditions
range only over feasible pure profiles. After Tardos and Wexler, §19.4.3. -/
structure UtilityGame.Predicates {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (G : UtilityGame ι A) where
  IsValid : Prop
  IsBasic : Prop
  IsMonotone : Prop
  valid_iff : IsValid ↔ IsSubmodular G.socialValue ∧
    (∀ s : G.Profile, ∑ i, G.toStrategicGame.payoff i s ≤ G.profileValue s) ∧
    (∀ (s : G.Profile) (i : ι), G.marginalValue s i ≤ G.toStrategicGame.payoff i s)
  basic_iff : IsBasic ↔ IsValid ∧
    ∀ (s : G.Profile) (i : ι), G.toStrategicGame.payoff i s = G.marginalValue s i
  monotone_iff : IsMonotone ↔ Monotone G.socialValue

/-- **Valid, basic and monotone utility games on a ground set.** Each of finitely many players
chooses an element from a nonempty finite action set. Write $X$ for the set of choices in a
pure profile and $X_{-i}$ for the choices of the other players. An element chosen twice is
still present when one of its players is omitted. Let $u_i$ be player $i$'s payoff and $V$
the social value of a finite set of elements.

Validity requires diminishing returns for $V$ on the whole ground set, and at every profile
both $\sum_i u_i \le V(X)$ and $u_i \ge V(X)-V(X_{-i})$ for each player. Basicness also
requires equality in every individual bound. Monotonicity is the separate condition that
$V$ is nondecreasing under inclusion on all finite subsets.

Source: É. Tardos and T. Wexler, *Network Formation Games and the Potential Function Method*,
§19.4.3, p. 502 of the authors' chapter. They take the ground set to be the union of the
players' action sets; here it may also contain unavailable elements. -/
def utilityGamePredicates {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (G : StrategicGame ι (fun i => {a : A // a ∈ S i}))
    (V : Finset A → ℝ) : (UtilityGame.mk S G V).Predicates :=
  let game := UtilityGame.mk S G V
  let valid := IsSubmodular V ∧ (∀ s : game.Profile, ∑ i, G.payoff i s ≤ game.profileValue s) ∧
    ∀ (s : game.Profile) (i : ι), game.marginalValue s i ≤ G.payoff i s
  { IsValid := valid
    IsBasic := valid ∧ ∀ (s : game.Profile) (i : ι), G.payoff i s = game.marginalValue s i
    IsMonotone := Monotone V
    valid_iff := Iff.rfl
    basic_iff := Iff.rfl
    monotone_iff := Iff.rfl }

end Cslib.GameTheory
