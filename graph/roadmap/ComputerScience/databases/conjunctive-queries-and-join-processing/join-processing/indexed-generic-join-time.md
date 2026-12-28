# Running time of Generic-Join in a fixed attribute order

Fix a full natural join $Q$ on a nonempty finite set of attributes and a total order on them. Let the nonempty attribute sets $e$ cover all attributes. For finite nonempty set relations $R_e$ put $L=\sum_e |R_e|$, and for any fractional edge cover $x$ put

$$
B_x=\prod_e |R_e|^{x_e},\qquad x_e\ge 0,\quad \sum_{e\ni v}x_e\ge 1\ \text{for each attribute }v.
$$

At each prefix, intersect the lists of possible next values from all relations containing the next attribute, restricted by the prefix. Recurse on every common value and emit complete tuples. Under indexed prefix search with smallest-list scans, the time with indexes in place is $O_Q(B_x\log(2+L))$. Including sorting and indexing the input, it is

$$
O_Q\big((L+B_x)\log(2+L)\big).
$$

The constants may depend on the fixed query. An empty input relation can instead be detected before the search, giving an empty join. The input term is separate even for a cover assigning zero weight to a large relation.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Cost conventions for full join algorithms](full-join-cost-conventions.md)

## Proof depends on

- [Generic-Join computes the full join](generic-join-computes-the-full-join.md)
- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)
- [Query decomposition lemma for the AGM bound](../tractable-conjunctive-queries/join-processing-proof-ingredients/query-decomposition-lemma-for-the-agm-bound.md)

## Expansion

A good expansion first compares the statement with the special case of cardinality constraints in the first paper cited below. It then states on separate pages:

- the prefixes visited at each level, as the join of the projections of the relations to the attributes fixed so far;
- the bound of the sum, over these prefixes, of the length of the shortest list of next values by $B_x$;
- the cost of building the indexes.

## Sources

- The main result is derived here.
- H. Q. Ngo, *Worst-Case Optimal Join Algorithms: Techniques, Results, and Open Problems*, PODS 2018, [arXiv:1803.09930v3](https://arxiv.org/pdf/1803.09930v3), §5.1, Algorithm 3 and Theorem 5.1, for the running time under acyclic degree constraints, and the end of §4, (57), for the polymatroid bound, which for cardinality constraints is the AGM bound (not read; unverified). This page is the special case of cardinality constraints; the AGM bound is at most $B_x$ for every cover $x$.
- H. Q. Ngo, C. Ré and A. Rudra, *Skew strikes back: new developments in the theory of join algorithms*, SIGMOD Record 42(4) (2013), [arXiv:1310.3314](https://arxiv.org/abs/1310.3314), Algorithm 3 (not read; unverified), for the name Generic-Join.
