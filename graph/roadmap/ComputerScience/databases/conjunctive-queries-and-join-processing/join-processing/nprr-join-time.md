# Running time of the NPRR join algorithm

Let $Q$ be a full natural join of $m\ge 1$ finite nonempty set relations $R_e$ on nonempty attribute sets covering $n\ge 1$ attributes. Given a fractional edge cover $x$, so $x_e\ge 0$ and $\sum_{e\ni v}x_e\ge 1$ at every attribute $v$, the join algorithm of Ngo, Porat, Ré and Rudra computes all tuples of $Q$ in time

$$
O\left(mn\prod_e |R_e|^{x_e}+n^2\sum_e |R_e|+m^2n\right).
$$

Here the query size is explicit. The terms account respectively for join evaluation, input preprocessing and query planning. The bound assumes linear input-plus-output join operations, amortized with hashing; sorting instead permits an additional logarithmic factor. An empty relation allows an immediate empty result once detected.

## Depends on

- [Natural join queries, their hypergraphs and fractional edge covers](natural-join-queries-their-hypergraphs-and-fractional-edge-c.md)
- [Cost conventions for full join algorithms](full-join-cost-conventions.md)

## Proof depends on

- [AGM output-size bound for join queries](agm-output-size-bound-for-join-queries.md)

## Expansion

A good expansion first checks the statement, and its assumption on join operations, against the places cited below. It then specifies the query plan, the indexes it needs and the recursive choice between joining candidates and filtering them. It separates the proof of correctness from the bound on candidate work and from the two preprocessing costs.

## Sources

- H. Q. Ngo, E. Porat, C. Ré and A. Rudra, *Worst-case Optimal Join Algorithms*, PODS 2012, [arXiv:1203.1952](https://arxiv.org/pdf/1203.1952), Theorem 5.1 and Remark 5.2, and §2, footnote 3, for the assumption on join operations (not read; unverified).
