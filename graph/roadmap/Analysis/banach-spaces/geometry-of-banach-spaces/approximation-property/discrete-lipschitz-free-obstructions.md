# Bounded approximation obstructions for discrete Lipschitz-free spaces, as a statement

For a pointed metric space $(M,o)$, let $\operatorname{Lip}_0(M)$ be the real Lipschitz functions vanishing at $o$, normed by the supremum of absolute slopes over distinct pairs. Its real free space is the norm-closed linear span of evaluations $\delta_x:f\mapsto f(x)$ in the continuous dual. The approximation property requires that for every compact set $K$ and $\epsilon>0$ a bounded finite-rank real-linear operator approximate the identity with errors bounded on $K$ by a common $\eta<\epsilon$; its $\Lambda$-bounded form also requires operator norm at most $\Lambda$.

This is the statement that the following two assertions hold.

1. For each integer $p\ge1$ there is a countable pointed metric space with every distinct pair at distance at least one and all distances at most $B_p=300p^2+150p+5$. There is a finite set $A$ containing $o$ such that every operator $T$ of finite rank and norm at most $p$ on this free space has $\|T\delta_x-\delta_x\|\ge1/2$ for some $x\in A$.
2. There is a countable pointed metric space with every distinct pair at distance at least one, unbounded and not proper, whose free space has the approximation property but not its $\Lambda$-bounded form for any real $\Lambda\ge1$.

Godefroy and Ozawa (2014) state, crediting it to Kalton, "Question 1. Let $M$ be an arbitrary uniformly discrete metric space … Does $\mathfrak{F}(M)$ have the BAP?", noting that the approximation property itself holds. A negative answer has been claimed in an OpenAI preprint, "A uniformly discrete counterexample to bounded approximation in Lipschitz-free spaces" (26 September 2026).

## Depends on

- [Approximation property](has-approximation-property.md)
- [Lipschitz-free space of a pointed metric space](lipschitz-free-space.md)
- [Uniformly discrete metric space](uniformly-discrete-metric-space.md)

## Proof depends on

- [Lipschitz-free spaces over uniformly discrete metric spaces have the approximation property](uniformly-discrete-free-space-has-approximation-property.md)

## Expansion


The definitions of the real Lipschitz-free space and uniform discreteness are covered, as is the approximation-property part of the second assertion. Add a standalone definition of the bounded approximation property and source-located pages for the preprint’s proof of the quantitative finite-witness obstruction and its construction of an unbounded, nonproper example with no bounded approximation property.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.DiscreteFree.source_endpoints` in the challenge file [lean/ComparatorChallenges/DiscreteLipschitzFree.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DiscreteLipschitzFree.lean#L139-L157), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/DiscreteLipschitzFree.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- G. Godefroy and N. Ozawa, *Free Banach spaces and the approximation properties*, Proc. Amer. Math. Soc. 142 (2014), 1681–1687, <https://doi.org/10.1090/S0002-9939-2014-11933-2>: Question 1, credited there to Kalton; read in [arXiv:1201.0847](https://arxiv.org/abs/1201.0847).
- OpenAI, *A uniformly discrete counterexample to bounded approximation in Lipschitz-free spaces* (26 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Failure-of-Bounded-Approximation-in-a-Lipschitz-Free-Space-over-a-Uniformly-Discrete-Metric-Space-September-26-2026/main.pdf). The source is a preprint; no published version is listed.
- One of the sources given here is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read, so we have not checked the statement against it.
