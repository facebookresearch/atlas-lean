# Week 5: The round-robin draft

**Goal.** Run a round-robin draft by hand, check that each pick is legal, and understand the proof that every legal draft with nonnegative additive values is EF1, ties and an incomplete last round included. Compare it with envy-cycle elimination, which reaches EF1 for monotone valuations.

**Prerequisites.** Week 4 (EF1); modular arithmetic for turn numbers; injective maps between finite sets.

## The draft

Fix an order of the `n ≥ 1` agents. At zero-based turn `t`, the agent in position `t mod n` takes a good it values most among those still available; any maximizer may be taken. The draft ends when the goods run out, so the last round may be incomplete. In Lean ([`RoundRobin.lean`](../../../MathlibExt/GameTheory/FairDivision/RoundRobin.lean)):

- `roundRobinAllocation order pick` gives the good taken at turn `t` to the agent at position `t mod n`;
- `IsRoundRobinDraft order v pick` says the pick at every turn `t` is weakly preferred, by the agent choosing at `t`, to every good picked at turn `t` or later (exactly the goods still available);
- `exists_roundRobinDraft` (Lean theorem): for every order and all real values a complete legal draft exists;
- `IsRoundRobinDraft.isEF1` (Lean theorem): with nonnegative values, every legal draft gives an EF1 allocation, however ties are broken.

Source: Caragiannis et al., *The Unreasonable Fairness of Maximum Nash Welfare* (EC 2016; ACM TEAC 7(3), 2019), §1.3 and the argument opening §3.

## Why the draft is EF1

Take agents `i` and `j` and remove `j`'s **first** pick. Every remaining pick of `j` was made in some round `r ≥ 2` (counting rounds from `1`). In round `r − 1`, agent `i` picked while that good was still available, so `i`'s round-`(r−1)` pick is worth at least as much to `i`. Different rounds give different picks of `i`, so this is an injection from "`j`'s picks after the first" into `i`'s bundle that never decreases `i`'s value. With nonnegative values, the extra goods `i` may hold only help. If `i` comes before `j` in the order, `i` also has a same-round pick before each of `j`'s picks, and no removal is needed at all.

The proof removes `j`'s first pick, which need not be the good `i` values most. The incomplete last round causes no trouble: the injection only uses rounds in which `j` picked.

**Contrast: envy-cycle elimination.** Lean also proves EF1 existence by Lipton, Markakis, Mossel and Saberi's procedure (EC 2004, Theorem 2.1, Lemma 2.2): `ef1_existence` in [`Indivisible.lean`](../../../MathlibExt/GameTheory/FairDivision/Indivisible.lean) for additive values, and `envyCycleElimination_allRuns` in [`EnvyCycleElimination.lean`](../../../MathlibExt/GameTheory/FairDivision/EnvyCycleElimination.lean) for arbitrary monotone bundle valuations, where every legal run terminates in a complete EF1 allocation. The draft needs additivity; envy-cycle elimination does not.

## Exercises

**5.1 (warm-up).** Two agents, agent `0` first. Goods `0, 1, 2`; agent `0` values them `(8, 3, 2)` and agent `1` values them `(9, 1, 4)`. Check that the chronological picks `0, 2, 1` form a legal draft, give the allocation, and decide EF, EF1 and EFX₀. Then explain why `0, 1, 2` is not a legal draft.

**5.2 (application).** Three agents in order `1, 2, 3` and five goods `a, b, c, d, e` with values

| | a | b | c | d | e |
|---|---|---|---|---|---|
| agent 1 | 5 | 4 | 3 | 2 | 1 |
| agent 2 | 4 | 1 | 5 | 2 | 3 |
| agent 3 | 3 | 4 | 1 | 5 | 2 |

Run the draft, write the bundles, check every pair for envy and EF1, and for agent `3` versus agent `1` write the injection used in the proof. Is the allocation proportional?

**5.3 (challenge).** (a) Two agents with identical values `(3, 3, 1, 1)` on goods `a, b, c, d`. Show that if agent `1` (first) ignores greediness and the picks are `c, a, d, b`, the result is not EF1. Which hypothesis of `IsRoundRobinDraft.isEF1` fails? (b) Show from 5.1 that round robin need not be EFX₀. (c) With no goods, what does the draft return, and why is it EF1?

## Worked solutions

**5.1.** Turn `0`, agent `0`: available `0, 1, 2` worth `8, 3, 2`; good `0` is a maximizer. Turn `1`, agent `1`: available `1, 2` worth `1, 4`; good `2` is the maximizer. Turn `2`, agent `0`: only good `1` is left. Bundles `A₀ = {0, 1}`, `A₁ = {2}`. Agent `0` has `11` and sees `2`. Agent `1` has `4` and sees `9 + 1 = 10`: not EF. Removing good `0` leaves `1 ≤ 4`: EF1. Removing good `1` leaves `9 > 4`: not EFX₀. The picks `0, 1, 2` are illegal at turn `1`: agent `1` takes good `1` (worth `1`) while good `2` (worth `4`) is still available. Lean examples in [`DraftExercises.lean`](../../../MathlibExtTest/GameTheory/FairDivision/DraftExercises.lean): the values are `weights`, the picks `picks`; `legal` proves the draft legal, `wrong_pick` proves `0, 1, 2` illegal, and `outcome` gives the bundles, EF1 (through `IsRoundRobinDraft.isEF1`) and not EF. The failure of EFX₀ is checked by hand.

The repository's own test ([`RoundRobin.lean` test](../../../MathlibExtTest/GameTheory/FairDivision/RoundRobin.lean)) is a Lean example with ties: agent `1` picks first, agent `0` values goods `(5, 1, 1)`, agent `1` values them `(3, 1, 3)`. Both `0, 1, 2` and `0, 2, 1` are legal; agent `0` ends with value `1`, sees `6`, and only removing good `0` restores the comparison.

**5.2.** Turn 0, agent 1 takes `a` (5). Turn 1, agent 2 chooses among `b, c, d, e` worth `1, 5, 2, 3`: takes `c`. Turn 2, agent 3 chooses among `b, d, e` worth `4, 5, 2`: takes `d`. Turn 3, agent 1 chooses among `b, e` worth `4, 1`: takes `b`. Turn 4, agent 2 takes `e`. Agent 3 has no second turn: the last round is incomplete.

Bundles `A₁ = {a, b}`, `A₂ = {c, e}`, `A₃ = {d}`. Values (row: observer; column: bundle):

| | A₁ | A₂ | A₃ |
|---|---|---|---|
| agent 1 | **9** | 4 | 2 |
| agent 2 | 5 | **8** | 2 |
| agent 3 | 7 | 3 | **5** |

Only agent 3 envies, and only agent 1. Removing `a` leaves `4 ≤ 5` and removing `b` leaves `3 ≤ 5`, so EF1 holds (here even EFX₀ for this pair). The proof's injection: remove agent 1's first pick `a`; agent 1's remaining pick `b` (round 2) maps to agent 3's round-1 pick `d`, and `v₃(d) = 5 ≥ 4 = v₃(b)`. Totals are `15` for every agent, so PROP asks each for at least `5`: agent 3 meets it with equality. Checked by hand.

**5.3.** (a) Agent 1 ends with `{c, d}` worth `2`, agent 2 with `{a, b}` worth `6`. Removing either good leaves `3 > 2`: not EF1. The draft is not legal at turn 0 (agent 1 takes `c` while `a` worth `3` is available), so `IsRoundRobinDraft` fails and the theorem says nothing. Checked by hand. (b) In 5.1, removing good `1` from `{0, 1}` leaves agent 1 envious. (c) Every bundle is empty and the EF1 condition has nothing to check, since it only constrains nonempty bundles. The last example in the [`RoundRobin` tests](../../../MathlibExtTest/GameTheory/FairDivision/RoundRobin.lean) shows the empty draft exists and gives even the first agent an empty bundle.
