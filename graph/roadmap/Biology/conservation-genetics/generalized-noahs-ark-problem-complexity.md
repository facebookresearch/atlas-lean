# Parameterized complexity of the generalized Noah's Ark problem

Komusiewicz and Schestag leave open whether the Generalized Noah's Ark Problem admits a pseudopolynomial-time algorithm or is strongly NP-hard, and whether there exists a fixed-parameter algorithm for it with respect to the number of distinct costs plus distinct survival probabilities, or with respect to the budget.

**Problem.** An $X$-tree $T=(V,E,\lambda)$ is a rooted tree with leaf set $X=\{x_1,\dots,x_{|X|}\}$ and edge weights $\lambda:E\to\mathbb{N}$. Each taxon $x_i$ has a project list $P_i=(p_{i,1},\dots,p_{i,\ell_i})$ of projects $p_{i,j}=(c_{i,j},w_{i,j})\in\mathbb{N}_0\times(\mathbb{Q}\cap[0,1])$, a cost and a survival probability, ordered so that $c_{i,j}<c_{i,j+1}$ and $w_{i,j}<w_{i,j+1}$. For a choice $S=\{p_{1,j_1},\dots,p_{|X|,j_{|X|}}\}$ of one project per taxon, $\mathrm{Cost}(S)=\sum_ic_{i,j_i}$ and the expected phylogenetic diversity is

$$PD_T(S)=\sum_{(u,v)\in E}\lambda(u,v)\Big(1-\prod_{x_i\in\mathrm{off}(v)}\big(1-w_{i,j_i}\big)\Big),$$

where $\mathrm{off}(v)$ is the set of leaves below $v$. The Generalized Noah's Ark Problem (GNAP) asks, given $T$, the project lists, $B\in\mathbb{N}_0$ and $D\in\mathbb{Q}_{\ge 0}$, whether some $S$ has $PD_T(S)\ge D$ and $\mathrm{Cost}(S)\le B$. Let $\mathrm{var}_c$ be the number of distinct costs and $\mathrm{var}_w$ the number of distinct survival probabilities in the instance. Unit-Cost NAP is the special case with two projects $(0,a_i)$ and $(c_i,b_i)$ per taxon in which every project of positive survival probability has cost $1$.

**Questions.** (a) Does GNAP admit a pseudopolynomial-time algorithm, or is it strongly NP-hard? (b) Is GNAP fixed-parameter tractable with respect to $\mathrm{var}_c+\mathrm{var}_w$? (c) Is GNAP fixed-parameter tractable with respect to the budget $B$, and is Unit-Cost NAP?

## What would settle it

For (a): an algorithm with running time polynomial in the input size and the magnitudes of the numbers, or a strong NP-hardness proof. For (b) and (c): an algorithm with running time $f(k)\cdot|I|^{O(1)}$ for the parameter $k$ in question, or W[1]-hardness (or para-NP-hardness) for that parameter.

## Status

Status (as of 2026-12-12): Open problem as posed by Komusiewicz and Schestag (2026, Section 6 "Discussion" of arXiv:2307.03518v3). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source states: "it is not known whether GNAP admits a pseudopolynomial-time algorithm or whether GNAP is strongly NP-hard. Moreover, it remains open whether GNAP is FPT with respect to $\mathrm{var}_c+\mathrm{var}_w$ or the budget $B$. The latter is unresolved even for Unit-Cost NAP." Its Table 1 records, among other results, an XP algorithm for $\mathrm{var}_c+\mathrm{var}_w$ and for $B$, and NP-hardness of Unit-Cost NAP on ultrametric trees of height three. Pardi and Goldman give a pseudopolynomial algorithm for the special case in which each taxon either surely survives at a cost or surely goes extinct, and Weitzman introduced the Noah's Ark problem.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: it carries three separately posed questions, each a disjunction between an algorithm and a hardness result. Planned pages: (1) $X$-trees with natural edge weights, project lists with costs and rational survival probabilities, the expected phylogenetic diversity $PD_T(S)$, the decision problem GNAP and its special case Unit-Cost NAP; (2) the parameters $\mathrm{var}_c$, $\mathrm{var}_w$ and $B$; (3) the propositions "GNAP admits a pseudopolynomial-time algorithm" and "GNAP is strongly NP-hard"; (4) for each of the parameters $\mathrm{var}_c+\mathrm{var}_w$ and $B$ (and for Unit-Cost NAP with parameter $B$), the proposition that the problem is fixed-parameter tractable.

## Sources

- C. Komusiewicz, J. Schestag, "A multivariate complexity analysis of the Generalized Noah's Ark Problem", *Discrete Applied Mathematics* 382 (2026), 137–154. <https://doi.org/10.1016/j.dam.2025.11.037>; Section 2.4 and Section 6 of arXiv:2307.03518v3. <https://arxiv.org/abs/2307.03518v3>
- F. Pardi, N. Goldman, "Resource-aware taxon selection for maximizing phylogenetic diversity", *Systematic Biology* 56(3) (2007), 431–444. <https://doi.org/10.1080/10635150701411279>
- M. L. Weitzman, "The Noah's Ark problem", *Econometrica* 66(6) (1998), 1279–1298. <https://doi.org/10.2307/2999617>
