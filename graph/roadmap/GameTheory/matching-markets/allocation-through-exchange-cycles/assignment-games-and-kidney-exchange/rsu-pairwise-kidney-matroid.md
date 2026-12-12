# Pairwise kidney exchange matroid

In pairwise kidney exchange with 0-1 preferences, the sets of simultaneously matchable patients form a matroid, every Pareto efficient matching matches the same number, and priority mechanisms are strategy-proof.

**Setting.** Pairwise kidney exchange on the undirected compatibility graph $G=(P,E)$, in which two pairs are joined when the donor of each is compatible with the patient of the other: allocations are matchings. Each patient is indifferent among all compatible kidneys and prefers any of them to none. A set $Q\subseteq P$ is matchable if some matching covers every pair in $Q$. A priority mechanism fixes an order of pairs and, going down the order, matches each pair if possible while keeping all previously matched pairs matchable.

**Theorem (Roth, Sonmez and Unver 2005).** (i) The matchable sets are the independent sets of a matroid on $P$. (ii) A matching is Pareto efficient iff the set of pairs it covers is a maximal matchable set; consequently all Pareto efficient matchings cover the same number of pairs, equal to twice the maximum number of edges in a matching. (iii) Every priority mechanism is Pareto efficient and strategy-proof: no patient gains by reporting only a subset of her compatible pairs as acceptable.

## Expansion

- Recall the Edmonds-Fulkerson matching matroid: subsets of covered vertex sets of matchings satisfy the matroid exchange axiom via alternating paths.
- Maximal independent sets of a matroid share one cardinality, giving (ii).
- The greedy structure of priority mechanisms and monotonicity of matchable sets give strategy-proofness.

## Depends on

- [Kidney exchange pools, allocations and individual rationality](../multi-hospital-kidney-exchange/kidney-exchange-pools-allocations-and-individual-rationality.md)

## Proof depends on

None.

## Sources

- [Roth, Sonmez and Unver, Pairwise kidney exchange, Journal of Economic Theory 125 (2005), 151-188](https://doi.org/10.1016/j.jet.2005.04.004)
