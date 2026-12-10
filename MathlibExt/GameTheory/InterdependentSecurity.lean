/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Order.Interval.Set.Basic
public import MathlibExt.GameTheory.NormalForm

@[expose] public section

/-!
# Interdependent security games

A finite binary investment game with independent sources of risk for each player.
Protection stops direct disasters and outgoing transmission, but not incoming transmission.
Each player incurs their loss at most once, regardless of how many sources cause a disaster.

## References

* Howard Kunreuther and Geoffrey Heal, *Interdependent Security*, Journal of Risk and
  Uncertainty 26 (2003), 231–249, §2 (the payoff table and the symmetric contagion externality).
* Geoffrey Heal and Howard Kunreuther, *Modeling Interdependent Risks*, Risk Analysis
  27 (2007), 621–634, the partial-protection model. The heterogeneous costs with
  non-additive loss are written explicitly in §3 of their working paper,
  *Interdependent Security: A General Model*, NBER Working Paper 10706 (2004).
-/

namespace MathlibExt.GameTheory

open scoped BigOperators NNReal

/-- **Interdependent security game.** On a finite player type `ι` with decidable equality,
each player chooses whether to invest (`true`) at nonnegative cost `c i`. For a given
player `i`, direct disaster has probability `p i` if `i` does not invest and zero
otherwise. Independently of that and of one another, the other noninvesting players `j`
transmit a disaster to `i` with probability `q j i`, whether or not `i` invests.
The diagonal of `q` is ignored. All probabilities lie in $[0,1]$.

The payoff is the negative of the sum of the investment cost (zero if not investing)
and the expected loss. The nonnegative loss `L i` is charged once if any disaster
occurs, so its multiplier is one minus the product of the no-disaster probabilities.
With no unprotected peers the peer product is one; the player type may be empty.

The model generalizes the symmetric cost model in Kunreuther and Heal,
*Interdependent Security*, §2, to heterogeneous risks, costs, and losses.
It uses the independent-transmission externality of Heal and Kunreuther,
*Modeling Interdependent Risks*, and omits baseline wealth. -/
def interdependentSecurityGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1) (q : ι → ι → Set.Icc (0 : ℝ) 1) :
    StrategicGame ι (fun _ => Bool) :=
  StrategicGame.ofCost (fun i s =>
    (if s i then (c i : ℝ) else 0) + (L i : ℝ) *
      (1 - (if s i then 1 else 1 - (p i : ℝ)) *
        ∏ j ∈ Finset.univ.erase i, (if s j then 1 else 1 - (q j i : ℝ)))) fun _ => inferInstance

/-- **Cost by investment choice in an interdependent security game.** Let `r` be the
 product of the no-transmission probabilities from the other players, with each
 protected peer contributing one. If `i` invests, its cost is `c i` plus `L i`
 times `1 - r`. Otherwise its cost is `L i` times `1 - (1 - p i) * r`. -/
theorem cost_interdependentSecurityGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c L : ι → ℝ≥0) (p : ι → Set.Icc (0 : ℝ) 1) (q : ι → ι → Set.Icc (0 : ℝ) 1)
    (i : ι) (s : ι → Bool) :
    (interdependentSecurityGame c L p q).cost i s =
      let r := ∏ j ∈ Finset.univ.erase i, (if s j then 1 else 1 - (q j i : ℝ))
      if s i then (c i : ℝ) + (L i : ℝ) * (1 - r)
      else (L i : ℝ) * (1 - (1 - (p i : ℝ)) * r) := by
  rw [interdependentSecurityGame, StrategicGame.cost_ofCost]
  cases s i <;> simp

end MathlibExt.GameTheory
