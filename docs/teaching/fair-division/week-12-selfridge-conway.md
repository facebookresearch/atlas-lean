# Week 12: Selfridge–Conway

**Goal.** Complete the Selfridge–Conway protocol for three agents, run it exactly on two inputs, and prove that every legal run is envy-free and proportional, in every tie branch, using at most five cut points.

**Prerequisites.** Week 11 (trisection, trimming, the partition of the cake into stage-1 pieces and trimmings).

## The protocol

Agents `0`, `1`, `2` are the cutter, trimmer and chooser of week 11. Stage 1 starts from the three stage-1 pieces (two untrimmed pieces and `T`, which is untrimmed too if there was no trim) and the trimmings.

**Stage 1.** Agent `2` takes a stage-1 piece it values most. Agent `1` takes a piece it values most among the two left, and must take `T` if it trimmed and `T` is still there. Agent `0` takes the last piece, which is always untrimmed.

**Stage 2.** If a trim occurred, the member of `{1, 2}` holding `T` is the **recipient** `R`; the other is the **scrap cutter** `C`. When no trim occurred, the protocol sets `R = 2` if the chooser took the named piece and `R = 1` otherwise; the roles do not affect the allocation of empty trimmings. Agent `C` trisects the trimmings into three pieces of equal value to itself, with two cut queries from the left end of the trimmings. Then `R` takes a piece it values most, agent `0` takes one it values most of the two left, and `C` gets the last. On a tie at the top in week 11 the trimmings are empty and stage 2 hands out three empty pieces.

**Cut points.** The run records the two initial trisection coordinates, the trim point, and two scrap-trisection coordinates. There are at most five distinct coordinates. On a tie the trim point is the named piece's existing right endpoint, not the answer to another trim query.

Sources: Procaccia, Handbook of Computational Social Choice (2016), §13.3.3, pp. 315–316; Brams and Taylor, American Mathematical Monthly 102 (1995), 9–18.

**Lean.** In [`SelfridgeConway.lean`](../../../MathlibExt/GameTheory/FairDivision/SelfridgeConway.lean) (namespace `MathlibExt.GameTheory.FairDivision.SelfridgeConway`), a `Run` records the piece the trimmer names (`top`), every agent's stage-1 pick (`pick`) and stage-2 pick (`scrapPick`). The cut coordinates are determined by the valuations and the choices, not chosen independently (`Run.cutPoints`). `Run.IsLegal` allows ties, but a tie does not override `trimmer_takes_trimmed`: if the chooser leaves the strictly trimmed piece, the trimmer must take it even when another favorite remains. The other conditions are `top_isLargest`, `pick_injective`, `chooser_best`, `trimmer_best`, `scrapPick_injective`, `recipient_best` and `cutter_best`. Each agent's share is `Run.allocation`. Lean theorems:

- `Run.IsLegal.isCakePartition_allocation`: the three shares are measurable, pairwise disjoint and cover exactly `[0, 1]`;
- `Run.IsLegal.isEnvyFree_allocation` and `Run.IsLegal.isProportional_allocation`: every legal run is envy-free and proportional;
- `Run.IsLegal.cutter_bound`: the cutter values the recipient's two pieces together at most as much as its own stage-1 piece;
- `Run.card_cutPoints_le`: at most five cut points; `Run.allocation_eq_union_cells` describes each share as two intervals;
- `exists_isLegal`: every profile has a legal run, namely `canonicalRun`, which takes the smallest index when several choices are legal (`canonicalRun_isLegal`); `selfridgeConway` is its allocation, with `isCakePartition_selfridgeConway`, `isEnvyFree_selfridgeConway` and `isProportional_selfridgeConway`.

## Why every legal run is envy-free

Values add over the two stages, so it suffices to bound each agent's comparison stage by stage, with one exception.

- **Agent 2** chooses first in stage 1, so it envies no stage-1 piece. In stage 2 it either chooses first (as `R`) or cut the trimmings into pieces it values equally (as `C`).
- **Agent 1** has at least two favorites among the three stage-1 pieces, so at least one survives agent `2`'s choice. Agent `1` takes a favorite among the pieces left. On a strict trim, the forced pick is itself a favorite; without a trim, nothing forces agent `1` to take the named piece. Stage 2 is as for agent `2`.
- **Agent 0** gets a whole third in stage 1 and chooses before `C` in stage 2, so it does not envy `C`. If a strict trim occurred, `R` holds `T`: either agent `2` took it or agent `1` was required to. Agent `0` may prefer `R`'s scrap alone, but `T` plus that scrap lies inside the original third. Thus even `R`'s whole share is worth at most agent `0`'s stage-1 piece. If there was no trim, every base piece is worth `1/3` to agent `0` and all scraps are empty. For example, with three uniform agents, name piece `0`, let agent `2` take piece `2` and agent `1` take piece `1`. Agent `0` gets the named piece, although the scrap recipient is agent `1`. The bound holds in both branches (`Run.IsLegal.cutter_bound`).

Proportionality follows: the final shares partition the cake, so summing an agent's three envy-free comparisons gives at least `1/3`.

## Exercises

**12.1 (warm-up).** Use week 11.1: agent `0` uniform, agent `1` = `D`, so `X₀ = [0, 1/3]`, `X₁ = (1/3, 2/3]`, `T = (2/3, 8/9]` and the trimmings are `(8/9, 1]`. Agent `2` has height `3/4` on `(0, 1/2]` and `5/4` on `(1/2, 1]`. Run both stages, choosing the leftmost piece when more than one pick is legal, and give the full 3 × 3 table of values. Check EF and PROP.

**12.2 (application).** Same agents `0` and `1`. Agent `2` now has heights `3/5` on `(0, 1/3]`, `6/5` on `(1/3, 2/3]`, `9/10` on `(2/3, 8/9]`, `12/5` on `(8/9, 17/18]` and `6/5` on `(17/18, 1]`. Check the mass, run both stages, and show that agent `0` envies `R`'s piece of the trimmings alone but not `R`'s share.

**12.3 (challenge).** (a) Write the envy-freeness proof for each branch: no trim; agent `2` takes `T`; agent `1` takes `T`. Use only the facts of week 11. (b) Prove that the six pieces of a run (three in stage 1, three in stage 2) partition `[0, 1]`. (c) In the data of 12.2, suppose agent `1` chose before agent `2` in stage 1 and took `X₁`. Which step of the proof fails, and by how much?

## Worked solutions

**12.1.** *Stage 1.* Agent `2` values `X₀, X₁, T` and the trimmings at `1/4, 1/3, 5/18, 5/36` (sum `1`). It takes `X₁`. `T` is available, so agent `1` takes it. Agent `0` gets `X₀`. *Stage 2.* `R` = agent `1`, `C` = agent `2`. Agent `2`'s density is constant `5/4` on the trimmings `(24/27, 1]`, so the cut points are `25/27` and `26/27`, and each piece is worth `5/108` to agent `2`. Agent `1` values each at `1/18` and takes the leftmost `(24/27, 25/27]`; agent `0` values each remaining piece at `1/27` and takes `(25/27, 26/27]`; agent `2` gets `(26/27, 1]`.

| observer \ share | agent 0 | agent 1 | agent 2 |
|---|---|---|---|
| agent 0 | **10/27** | 7/27 | 10/27 |
| agent 1 | 2/9 | **7/18** | 7/18 |
| agent 2 | 8/27 | 35/108 | **41/108** |

Each diagonal entry is the row maximum (agents `0` and `1` each have a tie), so the run is envy-free, and each diagonal entry exceeds `1/3`. Five cut points: `1/3, 2/3, 8/9, 25/27, 26/27`. Checked by hand; the general theorems above say every legal run, this one included, must pass these checks.

**12.2.** *Mass:* `(3/5)(1/3) + (6/5)(1/3) + (9/10)(2/9) + (12/5)(1/18) + (6/5)(1/18) = 1/5 + 2/5 + 1/5 + 2/15 + 1/15 = 1`. *Stage 1.* Agent `2` values `X₀, X₁, T` and the trimmings at `1/5, 2/5, 1/5, 1/5` and takes `X₁`; agent `1` takes `T`; agent `0` gets `X₀`. *Stage 2.* `C` = agent `2` cuts the trimmings into thirds of value `1/15`: from `8/9` at height `12/5`, the first cut is `8/9 + 1/36 = 11/12`, the second `11/12 + 1/36 = 17/18`; the last piece `(17/18, 1]` has height `6/5` and width `1/18`, value `1/15`. So `M₀ = (8/9, 11/12]`, `M₁ = (11/12, 17/18]`, `M₂ = (17/18, 1]`, of widths `1/36, 1/36, 1/18`. Agent `1` values them `1/24, 1/24, 1/12` and takes `M₂`. Agent `0` values the rest at `1/36` each and takes `M₀`. Agent `2` gets `M₁`.

| observer \ share | agent 0 | agent 1 | agent 2 |
|---|---|---|---|
| agent 0 | **13/36** | 5/18 | 13/36 |
| agent 1 | 5/24 | **5/12** | 3/8 |
| agent 2 | 4/15 | 4/15 | **7/15** |

Agent `0` values agent `1`'s trimmings piece `M₂` at `1/18`, more than its own `M₀` at `1/36`: envy of the stage-2 piece alone. Agent `1`'s share is `T ∪ M₂`, worth `2/9 + 1/18 = 5/18` to agent `0`, below its own `13/36`, because `T` and all of the trimmings together are worth only `1/3` to agent `0`. Checked by hand.

**12.3.** (a) *No trim:* agent `2` chooses first; agent `1` has two favorites among the three pieces, so one survives agent `2`'s choice; agent `0` values every piece at `1/3`; stage 2 hands out empty pieces. *Agent 2 takes `T`:* agent `1` takes a favorite of the remaining two, worth as much as `T` to it, so no stage-1 envy; `R` = agent `2` chooses first in stage 2; `C` = agent `1` is indifferent among its thirds; agent `0` chooses before agent `1` and is protected against agent `2` by the irrevocable advantage. *Agent 1 takes `T`:* symmetric with `R` = agent `1`, `C` = agent `2`, as in 12.1 and 12.2. (b) The stage-1 pieces and the trimmings partition `[0, 1]` (week 11), and the trimmings split into three disjoint consecutive intervals that cover them (`isCakePartition_stage`). (c) Agent `1` values `X₁` and `T` both at `1/3` and may take `X₁`. Agent `2` then chooses between `X₀` and `T`, worth `1/5` each, while it values agent `1`'s `X₁` at `2/5`: stage-1 envy of `1/5`. The step "agent `2` chooses first, so it envies no stage-1 piece" fails, and nothing in stage 2 is designed to repay agent `2`. A different order needs a different proof, even if a particular run happens to end envy-free. Parts (a) and (b) are the content of the Lean theorems; (c) is checked by hand.
