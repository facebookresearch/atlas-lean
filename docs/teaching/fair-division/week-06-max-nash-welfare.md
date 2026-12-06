# Week 6: Maximum Nash welfare

**Goal.** Define the maximum Nash welfare (MNW) rule carefully enough that zero values cannot break it, compute it on small instances, and understand why every MNW allocation is both EF1 and Pareto optimal. Compare the source's two-stage rule with a one-stage refinement and see that they select different allocations.

**Prerequisites.** Weeks 3–5; products of positive reals; the fact that a finite set of allocations has a maximizer for any real-valued objective.

## Two refinements of "maximize the product"

This week assumes nonnegative additive item values. An allocation has raw Nash product `∏ᵢ vᵢ(Aᵢ) = 0` if any agent receives zero utility. If **every** allocation leaves at least one agent with zero utility, all raw products tie at zero. The following refinements distinguish outcomes in that case.

- **Two-stage source rule** (Caragiannis, Kurokawa, Moulin, Procaccia, Shah and Wang, *The Unreasonable Fairness of Maximum Nash Welfare*, EC 2016, §3; ACM TEAC 7(3), 2019, Definition 3.1 and Algorithm 1, p. 12:8). Stage 1: choose a set `S` of agents of maximum size such that some allocation makes every member of `S` positive. Stage 2: among allocations giving every good to a member of `S`, maximize `∏_{i ∈ S} vᵢ(Aᵢ)`; agents outside `S` get nothing. Ties between several largest `S` may be broken arbitrarily.
- **One-stage refinement.** Let `P(A)` be the set of agents with positive value and `W(A) = ∏_{i ∈ P(A)} vᵢ(Aᵢ)` (the empty product is `1`). `A` is selected if no allocation has more positive agents, and no allocation with the same number of positive agents has a larger `W`. Allocations with *different* positive sets of the same size compete on `W`.

**Lean.** The source rule is `IsSourceMaxNashWelfareFor v S A` (for a fixed stage-1 choice `S`, with `IsSimultaneouslyPositive` and `IsLargestPositiveSet` for stage 1) and `IsSourceMaxNashWelfare` (for some `S`), in [`MaxNashWelfareSource.lean`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfareSource.lean). The one-stage rule is `IsMaxNashWelfare`, with `positiveAgents` and `positiveWelfare`, in [`MaxNashWelfare.lean`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfare.lean).

**Worthless goods.** If no agent positively values any good, the only feasible positive support is empty. When there is at least one good, no total owner map can send every good into that empty support, so the literal rule selects nothing. When there are no goods, the empty owner map already satisfies it. `IsCompletedSourceMaxNashWelfare` selects every allocation in the all-zero case: every bundle is worth `0` to everyone, so every allocation is EF1 and PO. The one-stage rule also selects every allocation.

## Main results (Lean theorems)

For nonnegative additive values:

- Source rule (Theorem 3.2): `IsSourceMaxNashWelfareFor.isEF1`, `IsSourceMaxNashWelfareFor.isParetoOptimal`, `IsSourceMaxNashWelfare.isEF1`, `IsSourceMaxNashWelfare.isParetoOptimal`, and the packaged `exists_isCompletedSourceMaxNashWelfare_isEF1_isParetoOptimal` (at least one agent: the completed rule selects some allocation, and every selected allocation is EF1 and PO).
- One-stage rule: `exists_isMaxNashWelfare` and `isParetoOptimal_of_isMaxNashWelfare` in [`MaxNashWelfare.lean`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfare.lean); `isEF1_of_isMaxNashWelfare` and the exchange inequality `exchange_le` in [`MaxNashWelfareEF1.lean`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfareEF1.lean).
- Bridges: when some allocation makes everyone positive, `univ` is a feasible support and hence the only possible maximum-cardinality support. For this forced choice the two rules agree (`isSourceMaxNashWelfareFor_univ_iff`); a one-stage allocation that keeps every good inside its positive set is a source outcome (`isSourceMaxNashWelfareFor_of_isMaxNashWelfare`); in general the rules differ (`exists_isSourceMaxNashWelfare_not_isMaxNashWelfare`).

## Why MNW is Pareto optimal and EF1

**PO (one-stage rule).** If `B` weakly improves everyone and strictly improves `j`, every agent positive under `A` stays positive under `B`. Maximality of the count forces `P(B) = P(A)`, and `j` is in it. The product over the same positive set is then strictly larger under `B`, contradicting maximality of `W`.

**EF1 (one-stage rule).** Suppose `i` and `j` are both positive and `g ∈ Aⱼ` leaves `j` positive. Moving `g` to `i` changes only two factors, so maximality gives the **exchange inequality**

  `(vᵢ(Aᵢ) + vᵢ(g)) · (vⱼ(Aⱼ) − vⱼ(g)) ≤ vᵢ(Aᵢ) · vⱼ(Aⱼ)`.

Write `a = vᵢ(Aᵢ)`, `b = vⱼ(Aⱼ)`, `x = vᵢ(g)` and `y = vⱼ(g) > 0`. Expanding gives `x (b − y) ≤ a y`. Now choose `g ∈ Aⱼ` maximizing `vᵢ(g) / vⱼ(g)`; then `vᵢ(Aⱼ) ≤ (x / y) · b`, because a sum of numerators over a sum of denominators is at most the largest ratio. Hence `vᵢ(Aⱼ) − x ≤ x (b − y) / y ≤ a`, which is EF1 with witness `g`. The zero cases (agent `i` with value `0`, goods worth `0` to `j`, or `j` left with nothing) need separate arguments, which is where the count-first refinement earns its keep.

**From the source rule to the one-stage rule.** Fix a source outcome `(S, A)` and multiply the values of the agents in `S` by one large constant `K ≥ 1` (`scaleOn`). Scaling an agent's values changes neither EF1 nor PO (`isEF1_scale_iff`, `isParetoOptimal_scale_iff`), and for large `K` every rival whose positive set misses a member of `S` loses a factor `K`, so `A` becomes a one-stage MNW allocation for the scaled values (`IsSourceMaxNashWelfareFor.exists_isMaxNashWelfare_scaleOn`). The one-stage theorems then transfer back.

## Exercises

**6.1 (warm-up).** Two agents and two goods. Agent `0` values goods `(3, 1)` and agent `1` values them `(1, 2)`. For each of the four allocations give the number of positive agents and `W`, and find the MNW allocation under both rules.

**6.2 (application).** (a) Two agents and one good worth `1` to agent `0` and `2` to agent `1`. Which allocations does each rule select? Is the outcome envy-free? (b) Two agents and two goods; agent `0` values good `0` at `1` and everything else is worth `0` to everyone. Show that giving good `g` to agent `g` is selected by the one-stage rule but not by the source rule. (c) One agent and one good worth `0`. What does each rule select?

**6.3 (challenge).** Agent `0` values goods `0, 1, 2` at `(4, 3, 0)` and agent `1` at `(0, 3, 4)`. Enumerate all eight allocations by positive count and `W`, find every MNW allocation, and check EF1 and PO for each. For the maximizer that gives goods `0, 1` to agent `0`, write the exchange inequality for moving good `1` to agent `1` and say why it holds with equality.

**Further exercise 6.4.** Three agents and goods `a, b`. Agent `1` values them `(2, 1)`, agent `2` values them `(1, 2)` and agent `3` values both at `0`. Show that every allocation maximizes the raw product, that giving both goods to agent `3` is Pareto dominated, and compute the MNW allocation.

## Worked solutions

**6.1.** Writing `(owner of good 0, owner of good 1)`:

| Allocation | Values | Positive agents | `W` |
|---|---|---|---|
| `(0, 1)` | `3, 2` | 2 | 6 |
| `(0, 0)` | `4, 0` | 1 | 4 |
| `(1, 0)` | `1, 1` | 2 | 1 |
| `(1, 1)` | `0, 3` | 1 | 3 |

Maximum count `2`, and `W = 6` wins: `(0, 1)` is the unique one-stage MNW allocation. The source rule must take `S = {0, 1}` (both can be positive at once), so it reduces to the full product and selects the same allocation (`isSourceMaxNashWelfareFor_univ_iff`). Lean examples: all four rows and `tA0_isMaxNashWelfare` in the [`MaxNashWelfare` tests](../../../MathlibExtTest/GameTheory/FairDivision/MaxNashWelfare.lean); the source-rule verdict is checked by hand from the bridge theorem.

**6.2.** (a) Either agent alone can be positive, never both, so the maximum count is `1`. The one-stage rule compares the supports `{0}` and `{1}` and selects only the allocation giving the good to agent `1` (`W = 2 > 1`). The source rule may choose `S = {0}`, and then the only allocation inside `S` gives the good to agent `0`; it may equally choose `S = {1}`. So it selects both. Neither is envy-free, but both are EF1 and PO. Lean examples: `twoStageGapVal`, `twoStageGap_isSourceMaxNashWelfareFor`, `twoStageGap_not_isMaxNashWelfare` in [`MaxNashWelfareSource.lean`](../../../MathlibExt/GameTheory/FairDivision/MaxNashWelfareSource.lean); `t1_rival_isSource`, `t1_isEF1_isParetoOptimal` and `t1_not_isEF` in its [tests](../../../MathlibExtTest/GameTheory/FairDivision/MaxNashWelfareSource.lean). (b) Agent `1` is worth `0` under every allocation and agent `0` at most `1`, so the one-stage rule asks for one positive agent with `W = 1`: giving good `0` to agent `0` achieves it, wherever the worthless good `1` goes. The source rule picks `S = {0}` and must give *every* good to agent `0`, so the allocation that leaves good `1` with agent `1` is not a source outcome. Lean examples: `t3_isMaxNashWelfare`, `t3_not_isSource`. (c) The one-stage rule selects the only allocation; the literal source rule selects nothing (stage 1 gives `S = ∅` and the good has nowhere to go); the completed rule selects it. Lean examples: `t4_all_isMaxNashWelfare`, `t4_no_source`, `t4_completed`.

**6.3.** Writing owners of goods `(0, 1, 2)`, the values `(v₀, v₁)` are:

| Owners | Values | Count | `W` | | Owners | Values | Count | `W` |
|---|---|---|---|---|---|---|---|---|
| `000` | 7, 0 | 1 | 7 | | `100` | 3, 0 | 1 | 3 |
| `001` | 7, 4 | 2 | **28** | | `101` | 3, 4 | 2 | 12 |
| `010` | 4, 3 | 2 | 12 | | `110` | 0, 3 | 1 | 3 |
| `011` | 4, 7 | 2 | **28** | | `111` | 0, 7 | 1 | 7 |

The MNW allocations (both rules, since `S = {0, 1}` is forced) are `001` and `011`. In `001`, agent `1` holds `{2}` worth `4` and values `{0, 1}` at `3`; agent `0` holds `{0, 1}` worth `7` and values `{2}` at `0`: envy-free, so EF1. In `011`, agent `0` holds `{0}` worth `4` and values `{1, 2}` at `3`; agent `1` holds `{1, 2}` worth `7` and values `{0}` at `0`: envy-free. Both are PO. Exchange inequality from `001` with `g = 1`: `(4 + 3) · (7 − 3) = 28 ≤ 7 · 4 = 28`. Equality holds because the move produces `011`, the other maximizer. Lean examples in the [`MaxNashWelfareEF1` tests](../../../MathlibExtTest/GameTheory/FairDivision/MaxNashWelfareEF1.lean): `t1_values` (values `7, 4`, `W = 28`), `t2_transfer_values` (the move gives `4, 7`), `tA_isMaxNashWelfare` and `tA_isEF1` for `001`. The full table and the verdicts for `011` are checked by hand.

**6.4.** Agent `3` always has value `0`, so the raw product is `0` for all nine allocations. Both goods to agent `3` gives `(0, 0, 0)`; `a → 1, b → 2` gives `(2, 2, 0)`, a Pareto improvement. At most two agents can be positive. Count `2` is reached by `a → 1, b → 2` (`W = 4`) and `a → 2, b → 1` (`W = 1`), so MNW gives `a` to agent `1` and `b` to agent `2` under both rules (the source rule's only largest positive set is `{1, 2}`). With both goods at agent `3`, no agent is positive and `W` is the empty product `1`; it loses on the count. Checked by hand.
