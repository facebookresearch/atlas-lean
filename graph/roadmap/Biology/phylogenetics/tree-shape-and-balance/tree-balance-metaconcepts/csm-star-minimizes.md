# The star tree minimizes 2-positive clade size metaconcepts

Let $f:\mathbb{R}_{\ge2}\to\mathbb{R}$ be 2-positive, not necessarily increasing, and let $\Phi^{\mathcal{N}}_f$ be the [clade size metaconcept](clade-size-metaconcept.md). For every $n\ge1$, the star tree $T^{star}_n$ (the one-vertex tree for $n=1$, otherwise the tree whose root is the only inner vertex) is the unique minimizer of $\Phi^{\mathcal{N}}_f$ on $\mathcal{T}^\ast_n$. The minimum value is $f(n)$ for $n\ge2$ and $0$ for $n=1$.

## Depends on

- [Clade size metaconcept](clade-size-metaconcept.md)

## Proof depends on

None.

## Expansion

Every tree with $n\ge2$ leaves has the root as an inner vertex of clade size $n$, so $\Phi^{\mathcal{N}}_f(T^{star}_n)=f(n)$, and any other tree adds at least one further positive term. For $n=1$ the single tree has no inner vertex and the value $0$; for $n\le2$ there is a single tree. 2-positivity is needed: as a derived example, for $f(x)=x-3$ and $n=3$ the caterpillar, not the star, is the minimizer. With $f(x)=x$, which is 2-positive, this gives the unique minimality of the star for the Sackin index on arbitrary trees.

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Proposition 3.22 (p. 36) and Lemma 3.28 (p. 39).
