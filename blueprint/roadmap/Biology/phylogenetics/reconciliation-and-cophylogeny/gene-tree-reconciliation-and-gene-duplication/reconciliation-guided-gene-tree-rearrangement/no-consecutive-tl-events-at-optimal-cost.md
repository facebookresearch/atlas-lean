# No consecutive TL events at optimal cost

This page concerns reconciliations of a gene tree with a dated species tree under a model with duplications, transfers and losses. It asks whether a gene node, in a reconciliation of minimum cost, can undergo two combined transfer-loss events directly one after the other.

**Setting.** Let $G$ be a rooted binary gene tree, $S$ a rooted dated species tree and $S'$ its subdivision (a vertex inserted on each branch at every speciation time, so that contemporaneous lineages are explicit). A reconciliation maps each gene node $u$ to a sequence $\alpha_1(u), \alpha_2(u), \dots$ of vertices of $S'$ annotated with events: speciation, duplication, horizontal transfer, loss, and the combined transfer-loss ($TL$) event, a transfer after which the copy that is not transferred is lost. Two $TL$ events of $u$ are consecutive when they annotate $\alpha_i(u)$ and $\alpha_{i+1}(u)$ for some $i$. Each event type has a non-negative cost, a $TL$ event costs $\tau + \lambda$, and the transfer cost $\tau$ and the loss cost $\lambda$ satisfy $\tau + \lambda > 0$. The cost of a reconciliation is the sum of the costs of its events, and a reconciliation is of optimal cost when its cost equals the minimum reconciliation cost $C(G,S')$ over all reconciliations of $G$ with $S'$.

**Lemma.** In a reconciliation of optimal cost, no gene node undergoes two consecutive $TL$ events.

## Expansion

This lemma lets the dynamic program that computes the reconciliation costs evaluate the $TL$ scenario of each cell after all other scenarios, from their already-computed costs.

## Sources

- T. H. Nguyen, V. Ranwez, S. Pointet, A.-M. A. Chifolleau, J.-P. Doyon, V. Berry, "Reconciliation and local gene tree rearrangement can be of mutual profit", Algorithms for Molecular Biology 8 (2013) 12, Lemma 1, <https://doi.org/10.1186/1748-7188-8-12>, PMCID PMC3871789.
