# Closedness of liftable tuples

**Lemma (Ma–Wu–Ye, Lemma 2.2, pp. 4–5).** Let $(M,\tau)$ be a tracial von Neumann algebra, let $\omega$ be a free ultrafilter on $\mathbb N$, and let $m\ge 1$ be an integer. Write $(M)_1$ for the operator-norm unit ball. For each $n\ge 1$, let $S_n$ be a nonempty subset of $((M)_1)^m$. The set of tuples in $(M^\omega)^m$ that have representatives $(x_{1,n},\ldots,x_{m,n})\in S_n$ for every $n$ is closed for the maximum of the $m$ coordinate trace $2$-norms.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Proof

For a tuple in $M^m$, take its distance to $S_n$ in the maximum coordinate $2$-norm. Each distance function is $1$-Lipschitz. Taking its ultralimit on representatives gives a well-defined $1$-Lipschitz function on $(M^\omega)^m$: changing representatives does not change the ultralimit, and the maximum of finitely many coordinate distances commutes with that limit. The tuples with representatives in $S_n$ at every coordinate have distance zero. Conversely, if the ultralimit distance is zero, choose a tuple in each $S_n$ within $1/n$ of the infimum distance at that coordinate. The chosen tuples are uniformly bounded and represent the original tuple because their coordinate errors tend to zero along $\omega$. The set in the statement is therefore the zero set of a continuous function (Lemma 2.2, pp. 4–5).

## Sources

- M. Ma, W. Wu and Y. Ye, [Orthogonal lifting and amenability in ultrapowers](https://arxiv.org/abs/2611.29924v1), §2, Lemma 2.2, pp. 4–5.
