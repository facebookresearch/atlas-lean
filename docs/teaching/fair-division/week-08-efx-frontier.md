# Week 8: The EFX frontier (literature as of 4 December 2026)

**Goal.** Separate the pointwise definition of EFX from the existence question, and read the frontier with its exact quantifiers and valuation classes. Prove two complete EFX₀ guarantees: assign each good to a different agent when there are enough agents, or use sorted cut-and-choose for two additive agents with any finite number of goods.

**Prerequisites.** Week 4 (EFX₀ and EFX₊), week 5 (EF1 always exists). Bring a habit of writing every quantifier explicitly.

## The question

> For every number of agents `n` and goods `m`, and every profile of nonnegative additive valuations, is there a **complete** allocation that is **EFX**?

Three things vary between papers and must be checked every time: which EFX convention (EFX₀ tests every good, EFX₊ only goods the observer values positively); whether the allocation is complete or may leave goods unassigned; and the valuation class (additive, submodular, general monotone). For additive valuations and `n ≥ 4` agents with many goods, the question is open on 4 December 2026. For general monotone valuations it has been answered in the negative (last row below).

## Selected literature results

The table is not an exhaustive catalog of restricted valuation classes. In the first four rows, EFX means **EFX₀**: each paper tests removal of any single good, not just a good of positive marginal value. Plaut and Roughgarden prove a general monotone theorem; the course separately proves its two-agent additive case below.

| Result | Agents, goods | Valuations | Complete? | Guarantee |
|---|---|---|---|---|
| Plaut and Roughgarden, *Almost Envy-Freeness with General Valuations*, SIAM J. Discrete Math. 34(2), 2020 (arXiv:1707.04769, Theorems 4.2–4.3) | 2 agents | general monotone | yes | EFX |
| Chaudhury, Garg and Mehlhorn, *EFX Exists for Three Agents*, Journal of the ACM 71(1), 2024 | 3 agents | additive | yes | EFX |
| Berger, Cohen, Feldman and Fiat, *Almost Full EFX Exists for Four Agents*, AAAI 2022 | 4 agents | additive | at most one good unassigned | EFX |
| Chaudhury, Kavitha, Mehlhorn and Sgouritsa, *A Little Charity Guarantees Almost Envy-Freeness*, SIAM J. Comput. 50(4), 2021 | `n` agents | general monotone | fewer than `n` goods unassigned, and no agent envies the unassigned pool | EFX |
| Alkassar, Fouz and Mehlhorn, *Complete EFX Allocations Exist for Four Additive Agents and Up to Nine Goods*, arXiv:2608.08590v1 (Definition 1, Theorem 1) | 4 agents, `m ≤ 9` | additive, nonnegative | yes | EFX₀ (zero-tolerant) |
| Prakash HV, *Complete 0.6477-EFX Allocations in Strongly Polynomial Time*, arXiv:2611.41829v1 | `n` agents | additive, nonnegative | yes | `α`-EFX, `α ≈ 0.647799`, the real root of `2x³ − 2x² + 2x − 1`; the previous bound for arbitrary `n` was `(√5 − 1)/2` |
| Akrami, Mackenzie, Mayorov, Mehlhorn, Srinivas, Suzuki and Weidenbach, *EFX Need Not Exist*, arXiv:2604.18216v4 | 3 agents, 8 goods; extends to all `n ≥ 3`, `m ≥ n + 5` | weighted-coverage (hence submodular), not additive | no EFX allocation exists | counterexample; with 3 agents and at most 7 goods EFX exists for any monotone valuations |

The weighted-coverage counterexample does not settle the additive question. Prakash’s [Theorem 1.1 and §1](https://arxiv.org/pdf/2611.41829v1) give an approximation: `α · vᵢ(Aⱼ \ {g}) ≤ vᵢ(Aᵢ)` for **every** `g ∈ Aⱼ`, including goods worth zero to `i`. Taking `α < 1` weakens the inequality, not the set of goods tested. Neither this result nor the four-agent nine-good theorem proves unrestricted exact existence.

## A theorem the course proves

**Few goods (Lean theorems).** If all values are nonnegative, an injective assignment of goods to agents is EFX₀ (`isEFX_of_injective`): each bundle is empty or a singleton, and removing the only good from a singleton leaves `∅`, worth `0`, which is at most any nonnegative own value. If there are no more goods than agents, an injection exists, so a complete EFX₀ allocation exists (`exists_isEFX_of_card_le`). Both are in [`PositiveGoods.lean`](../../../MathlibExt/GameTheory/FairDivision/PositiveGoods.lean).

This is a small theorem. It shows that the hard part of EFX is not the definition but having several goods in one bundle.

## Exercises

**8.1 (warm-up).** Three agents and three goods with arbitrary nonnegative values. Give an injective assignment, check EFX₀ pair by pair, and say whether it is EF. Then do the same with two goods and three agents. What does the theorem say about four goods and three agents?

**8.2 (application).** (a) Write the following three statements with explicit quantifiers and decide which are true for two agents with additive nonnegative values on three goods: "every EF1 allocation is EFX₀", "for every profile some complete allocation is EFX₀", "some single allocation is EFX₀ for every profile". (b) For the heavy profile `(3, 1, 1)` on two agents, give a complete EFX₀ allocation and a partial one with one good unassigned that is EFX₀ but must not be called complete. (c) Show that `f(x) = 2x³ − 2x² + 2x − 1` has exactly one real root and locate it to six decimal places.

**8.3 (challenge).** Prove that complete EFX₀ allocations exist for two agents with additive nonnegative values. Use this plan: agent `0` builds an EFX₀ partition for two copies of itself by giving goods, in decreasing order of `v₀`, to whichever of the two bundles currently has smaller `v₀` value; agent `1` chooses its preferred bundle; agent `0` takes the other. Run the plan on the heavy profile.

## Worked solutions

**8.1.** Give good `k` to agent `k`. Each bundle is a singleton, so for any `i ≠ j`, removing the good of `Aⱼ` leaves `∅` worth `0 ≤ vᵢ(Aᵢ)`; for `i = j`, removing `i`'s own good leaves `0 ≤ vᵢ(Aᵢ)`. This is `isEFX_of_injective`. EF holds exactly when each agent values its own good at least as much as each other good; with agents `0` and `1` both preferring good `0`, the agent without it envies. With two goods and three agents, one bundle is empty; the empty bundle imposes nothing and the argument is unchanged (`exists_isEFX_of_card_le`). For `m = 4 > n = 3` no injection exists and the theorem is silent; existence for three additive agents is the Chaudhury–Garg–Mehlhorn theorem, which Atlas does not prove.

**8.2.** (a) "`∀ A, EF1(A) → EFX₀(A)`" is false: week 4's split under heavy is EF1 and not EFX₀ (`heavy_isEF1_not_isEFX`). "`∀ v, ∃ A complete, EFX₀(v, A)`" is true for two agents (exercise 8.3). "`∃ A, ∀ v, EFX₀(v, A)`" is false: every complete allocation of three goods to two agents gives some agent `j` at least two goods; take the profile in which the other agent `i` values exactly the goods of `Aⱼ`, at `1` each. Then `vᵢ(Aᵢ) = 0`, while removing one good from `Aⱼ` leaves value at least `1`. The quantifier order changes the question. (b) Complete: agent `0` gets `{0}` (value `3`), agent `1` gets `{1, 2}` (value `2`). Agent `0` sees `2 ≤ 3`. Agent `1` sees `3 > 2`, but removing good `0` leaves `0 ≤ 2`. EFX₀ holds (not EF). Partial: `0 → 0`, `1 → 1`, good `2` unassigned; both bundles are singletons, so EFX₀ holds, but good `2` has no owner, so it is not a complete allocation and cannot count as an answer to the question. (c) `f′(x) = 6x² − 4x + 2` has discriminant `16 − 48 < 0`, so `f′ > 0` and `f` is strictly increasing: at most one root. `f(0) = −1 < 0 < 1 = f(1)` gives one root in `(0, 1)`. Bisection gives `f(0.6477985) < 0 < f(0.6477995)`, so the root is `0.647799` to six places. It lies strictly between `(√5 − 1)/2 ≈ 0.618034` and `2/3`. Parts (a) third statement, (b) and (c) are checked by hand.

**8.3.** *Building the partition.* Let `g` be the last good added to a bundle `X`. When it was added, `X` (without `g`) was the poorer bundle, so `v₀(X \ {g}) ≤ v₀(Y_then) ≤ v₀(Y)`, since `Y` only grows. Goods arrive in decreasing order, so `g` is the least valuable good in `X`, and for every `h ∈ X`, `v₀(X \ {h}) = v₀(X) − v₀(h) ≤ v₀(X) − v₀(g) ≤ v₀(Y)`. The same holds with `X` and `Y` swapped, so the partition is EFX₀ for two copies of agent `0`. *Choosing.* Agent `1` takes its preferred bundle, so it envies nothing, and with nonnegative values EF implies EFX₀ (week 4). Agent `0` receives the other bundle and is EFX₀ towards agent `1` by the partition property, which was stated for agent `0`'s own values. This is the cut-and-choose idea of Plaut and Roughgarden's two-agent theorem, with a simpler partition that works for additive values. *Heavy run.* Order `0, 1, 2` (values `3, 1, 1`): good `0` goes to `X` (tie, say `X`), good `1` to `Y` (poorer), good `2` to `Y` (`1 < 3`). Partition `{0}`, `{1, 2}` with values `3` and `2`. Agent `1` chooses `{0}`; agent `0` gets `{1, 2}` worth `2`, sees `3`, and removing good `0` leaves `0 ≤ 2`. **Lean theorem:** [`TwoAgentEFX`](../../../MathlibExt/GameTheory/FairDivision/TwoAgentEFX.lean) proves `exists_isSortedGreedyCut_of_antitone` for each sorted order, `IsSortedGreedyCut.isEFX_cutChooseAlloc` for each legal run and maximizing choice, and `exists_isEFX_fin_two` for every nonnegative additive profile on finitely many goods. The [worked tests](../../../MathlibExtTest/GameTheory/FairDivision/TwoAgentEFX.lean) verify `heavy_run`, `heavy_alloc` and `heavy_isEFX`, and show that unsorted greedy placement can fail.
