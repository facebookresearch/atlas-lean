/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.StrategicGame
public import CSLibExt.Algorithms.Lean.Approximation.MaxNTimesCoverage
public import CSLibExt.GameTheory.UtilityGame

@[expose] public section

namespace Cslib.GameTheory.UtilityGameWanted

open Finset MathlibExt.GameTheory

set_option linter.deprecated false

/-- A pure profile selects one element of each player's finite strategy set. -/
@[deprecated Cslib.GameTheory.UtilityGame.Profile +typeChanged (since := "2026-12-11")]
abbrev Profile {ι A : Type*} (S : ι → Finset A) :=
  ∀ i, {a : A // a ∈ S i}

/-- The finite set of selected elements, counting repeated selections once. -/
@[deprecated Cslib.GameTheory.UtilityGame.chosen +typeChanged (since := "2026-12-11")]
def chosen {ι A : Type*} [Fintype ι] [DecidableEq A]
    (S : ι → Finset A) (s : Profile S) : Finset A :=
  univ.image fun i => (s i).val

/-- The elements selected by players other than `i`, retaining any shared selection. -/
@[deprecated Cslib.GameTheory.UtilityGame.chosenWithout +typeChanged (since := "2026-12-11")]
def chosenWithout {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (s : Profile S) (i : ι) : Finset A :=
  (univ.erase i).image fun j => (s j).val

/-- A player's marginal contribution to social value. -/
@[deprecated Cslib.GameTheory.UtilityGame.marginalValue +typeChanged (since := "2026-12-11")]
def marginalValue {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (V : Finset A → ℝ) (s : Profile S) (i : ι) : ℝ :=
  V (chosen S s) - V (chosenWithout S s i)

/-- The three utility-game predicates together with their defining conditions. -/
structure Predicates {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (G : StrategicGame ι (fun i => {a : A // a ∈ S i}))
    (V : Finset A → ℝ) where
  IsValid : Prop
  IsBasic : Prop
  IsMonotone : Prop
  valid_iff : IsValid ↔
    Cslib.Algorithms.Lean.MaxNTimesCoverage.IsSubmodular V ∧
      (∀ s : Profile S, ∑ i, G.payoff i s ≤ V (chosen S s)) ∧
      (∀ (s : Profile S) (i : ι), marginalValue S V s i ≤ G.payoff i s)
  basic_iff : IsBasic ↔
    IsValid ∧ ∀ (s : Profile S) (i : ι), G.payoff i s = marginalValue S V s i
  monotone_iff : IsMonotone ↔ Monotone V

/-- **Valid, basic, and monotone utility games.** Players choose elements of finite strategy
sets `S i`; the underlying `StrategicGame` supplies real utilities and nonempty strategy
sets. The player type is finite so that the chosen set and total utility are finite.
Social value `V` depends only on the chosen set. Validity means submodularity, total utility
at most social value, and each utility at least that player's marginal contribution.
Basicness adds exact equality with the marginal contribution. Monotonicity of `V` is a
separate predicate. Omitting a player leaves elements also selected by other players present.

Sources: E. Tardos and T. Wexler, "Network Formation Games and the Potential Function Method",
in *Algorithmic Game Theory*, Cambridge University Press, 2007, §19.4.3; A. Vetta,
"Nash Equilibria in Competitive Societies, with Applications to Facility Location, Traffic
Routing and Auctions", FOCS 2002, §2.3. -/
def_wanted utilityGamePredicates {ι A : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A]
    (S : ι → Finset A) (G : StrategicGame ι (fun i => {a : A // a ∈ S i}))
    (V : Finset A → ℝ) : Predicates S G V

end Cslib.GameTheory.UtilityGameWanted
