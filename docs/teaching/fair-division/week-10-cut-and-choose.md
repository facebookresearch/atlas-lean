# Week 10: Cut and choose

**Goal.** Run cut and choose with two Robertson–Webb queries, verify that its two pieces partition the cake, and prove that the outcome is envy-free and proportional for every pair of valuations. Compute every cross-value exactly on a cutter whose half-cut is not unique, with a strict and a tied chooser, and see which guarantee depends on the cutter cutting sincerely.

**Prerequisites.** Week 9. From Part I, the two-agent equivalence of PROP and EF (exercise 3.3(d)).

## The protocol

Agent `0` (the cutter) answers `y = cut(0, 1/2)`, so `[0, y]` and `(y, 1]` are each worth `1/2` to it. Agent `1` (the chooser) answers `v = eval(0, y)` and takes `[0, y]` if `v ≥ 1/2`, otherwise `(y, 1]`; the cutter gets the other piece. Ties go to `[0, y]`, a fixed deterministic rule.

Source: Procaccia, *Cake Cutting Algorithms*, Handbook of Computational Social Choice (2016), §13.2, §13.3.1 and §13.4.

**Lean.** In [`CutAndChoose.lean`](../../../MathlibExt/GameTheory/FairDivision/CutAndChoose.lean) (namespace `MathlibExt.GameTheory.FairDivision.RobertsonWebb`):

- the cut answer `RWValuation.halfCut`, with `RWValuation.isLeast_halfCut` and `RWValuation.eval_halfCut_one`;
- the protocol `cutAndChoose V`, defined from the two answers by `cutAndChooseOfAnswers`;
- partition theorems `cutAndChoose_union` (the pieces cover `[0, 1]`), `cutAndChoose_disjoint`, `measurableSet_cutAndChoose`;
- fairness theorems `cutAndChoose_isEnvyFree` and `cutAndChoose_isProportional`;
- `isProportional_iff_isEnvyFree_of_fin_two`: for two agents and pieces of total value `1` to each agent, PROP and EF coincide.

`IsEnvyFree` and `IsProportional` here are the cake versions in the same namespace, different definitions from the Part I ones.

## Why it works

The cutter values both pieces at `1/2`, so it is indifferent and cannot envy. The chooser takes a piece it values at least `1/2`; since the pieces partition the cake, the other is worth at most `1/2` to it. Proportionality for two agents is the same statement, given that each agent's two pieces add to `1`. That totality is a real hypothesis: two empty pieces are envy-free (both agents compare `0` with `0`) and not proportional (Lean examples `isEnvyFree_empty`, `not_isProportional_empty` in the [`CutAndChoose` tests](../../../MathlibExtTest/GameTheory/FairDivision/CutAndChoose.lean), which also run the protocol on a uniform cutter with a uniform and a right-half chooser).

## The input for exercises 10.1–10.6

- **cutter:** density `2` on `[0, 1/4]` and on `[3/4, 1]`, zero in between.
- **strict chooser:** density `3/2` on `[0, 1/2]` and `1/2` on `(1/2, 1]`.
- **tie chooser:** density `4` on `[0, 1/8]` and `1` on `[1/2, 1]`.

Every answer below is a Lean example in [`CakeDivisionExercises.lean`](../../../MathlibExtTest/GameTheory/FairDivision/CakeDivisionExercises.lean) (namespace `MathlibExtTest.GameTheory.FairDivision.CakeDivisionExercises`), where the three valuations are `cutter`, `strictChooser` and `tieChooser`.

## Exercises

**10.1 (warm-up).** Find every valid answer to the cutter's query `cut(0, 1/2)`, and the answer the protocol uses. Is `3/4` valid?

**10.2 (application).** Run the protocol with the strict chooser. Give the pieces, the four cross-values (each agent's value for each piece), the four envy inequalities, and check EF and PROP from the numbers.

**10.3 (challenge).** Run the protocol with the tie chooser and give all cross-values and envy inequalities. Then prove, for arbitrary Robertson–Webb valuations, that a chooser who values `[0, y]` at exactly `1/2` is envy-free whichever piece it is given, while a chooser with a strict preference is not.

**Further exercises.**

**10.4.** (a) Give the strict chooser the piece it did not choose. Is the result envy-free? (b) Do the same for the tie chooser.

**10.5.** Suppose the cutter had answered the valid cut `3/4` instead. Run the protocol with the strict chooser. Is the allocation the same as in 10.2? Is it envy-free?

**10.6.** Let the valuation be a unit point mass at `1/2`. Show that `cut(0, 1/2)` has no answer and that it is not the measure of any Robertson–Webb valuation.

**10.7.** The cutter is `D` from week 9 (height `1/2` on `(0, 1/2]`, `3/2` on `(1/2, 1]`) and the chooser is uniform. Run the protocol and give the cross-values.

**10.8.** The cutter is uniform and the chooser is the right-half valuation (twice the length of the part of a set in `[1/2, 1]`). Let the cutter cut at any `y ∈ (1/2, 1)` instead of its sincere `1/2`. For which `y` does the chooser take `(y, 1]`? Show that the cutter can attain every value in `(1/2, 3/4)` but cannot attain `3/4` itself. Which guarantee survives insincere cutting?

## Worked solutions

**10.1.** The cutter's value of `[0, z]` is `2 min(z, 1/4) + 2 max(z − 3/4, 0)`: it rises to `1/2` at `z = 1/4`, stays there, and rises again after `3/4`. So the valid answers are exactly `[1/4, 3/4]`, and the protocol's least answer is `1/4`. `3/4` is valid but is not the protocol's answer. Lean: `cutter_eval_zero`, `cutter_validCuts`, `cutter_halfCut`, `threeQuarters_valid_not_halfCut`.

**10.2.** `y = 1/4`. The strict chooser values `[0, 1/4]` at `(3/2)(1/4) = 3/8 < 1/2` and takes `(1/4, 1]`; the cutter gets `[0, 1/4]`.

| | `[0, 1/4]` | `(1/4, 1]` |
|---|---|---|
| cutter | **1/2** | 1/2 |
| strict chooser | 3/8 | **5/8** |

Envy inequalities: `1/2 ≤ 1/2` and `1/2 ≤ 1/2` for the cutter, `3/8 < 5/8` (strict) and `5/8 ≤ 5/8` for the chooser. EF holds, and PROP holds since `1/2 ≥ 1/2` and `5/8 ≥ 1/2`. Lean: `cutAndChoose_strict`, `strict_crossValues`, `strict_envy_inequalities`, `strict_isEnvyFree`, `strict_isProportional`. The last two are proved from the four numbers, not from `cutAndChoose_isEnvyFree`; comparing the two proofs is the point.

**10.3.** The tie chooser values `[0, 1/4]` at `4 · (1/8) = 1/2`, so the tie rule gives it `[0, 1/4]` and the cutter `(1/4, 1]`. The tie chooser values `(1/4, 1]` at `1 · (1/2) = 1/2`; all four cross-values are `1/2`, and all four envy inequalities are `1/2 ≤ 1/2`. Lean: `cutAndChoose_tie`, `tie_crossValues`, `tie_envy_inequalities`. General claim: if the chooser values `[0, y]` at exactly `1/2`, it values `(y, 1]` at `1 − 1/2 = 1/2` (the pieces partition the cake and points are null), so either piece leaves it indifferent; the cutter is indifferent by construction. If the chooser's value `v` of `[0, y]` is not `1/2`, the piece it did not choose is worth `1 − v` or `v`, whichever is smaller, strictly below the other: giving it that piece creates envy. Checked by hand; 10.4 is the Lean instance.

**10.4.** (a) The strict chooser would hold `[0, 1/4]` worth `3/8` and see `(1/4, 1]` worth `5/8`: not envy-free. (b) The tie chooser's cross-values stay `1/2`: envy-free. Lean: `strict_swap_not_isEnvyFree`, `tie_swap_isEnvyFree`.

**10.5.** The strict chooser values `[0, 3/4]` at `3/4 + 1/8 = 7/8 ≥ 1/2` and takes it; the cutter gets `(3/4, 1]`, worth `1/2` to it. The cutter changes from `[0, 1/4]` in 10.2 to `(3/4, 1]` here. The allocation differs, but it is still envy-free: cross-values `1/2, 1/2` for the cutter and `1/8, 7/8` for the chooser. Envy-freeness depends on the cutter's half-cut, not on which half-cut. Lean: `strictChooser_eval_zero_threeQuarters`, `strict_cutAt_threeQuarters`, `strict_cutAt_threeQuarters_ne`, `strict_cutAt_threeQuarters_isEnvyFree`.

**10.6.** Every interval `(0, z]` has value `0` (if `z < 1/2`) or `1` (if `z ≥ 1/2`), so no `z` attains `1/2`. A Robertson–Webb valuation gives `{1/2}` measure `0`, but the point mass gives it `1`. Lean: `atom_supported`, `atom_no_halfCut`, `atom_not_rwValuation`.

**10.7.** `y = cut_D(0, 1/2) = 2/3` (week 9). The uniform chooser values `[0, 2/3]` at `2/3 ≥ 1/2` and takes it; the cutter gets `(2/3, 1]`. Cross-values: cutter `1/2` and `1/2`, chooser `2/3` (own) and `1/3`. Envy-free and proportional. Checked by hand.

**10.8.** For `y ∈ (1/2, 1)`, the chooser values `[0, y]` at `2(y − 1/2)`. It takes `(y, 1]` exactly when `2(y − 1/2) < 1/2`, that is `y < 3/4`, and then the cutter receives `[0, y]` worth `y`. So every value in `(1/2, 3/4)` is reachable, for example `0.7` with the chooser valuing `[0, 0.7]` at `0.4`. At `y = 3/4` the chooser values `[0, 3/4]` at exactly `1/2`, the tie rule gives it `[0, 3/4]`, and the cutter is left with `(3/4, 1]` worth `1/4`. The supremum `3/4` is not attained. *What survives:* the chooser always gets at least `1/2` and envies nothing, whatever the cut. *What does not:* the cutter's guarantee, and the claim that sincere cutting is in its interest; the Lean theorems assume the sincere answer `RWValuation.halfCut`. Checked by hand.
