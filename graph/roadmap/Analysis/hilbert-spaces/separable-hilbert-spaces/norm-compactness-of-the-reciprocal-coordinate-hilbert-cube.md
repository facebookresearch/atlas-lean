# Norm compactness of the reciprocal-coordinate Hilbert cube

In the real Hilbert space $\ell^2(\mathbb N)$ of sequences indexed by $n=1,2,\dots$ with $\sum_n |x_n|^2<\infty$, the set

$$
C=\{x:\ |x_n|\le 1/n\quad\text{for every }n\ge1\}
$$

is compact for the distance $\|x-y\|_2=(\sum_n|x_n-y_n|^2)^{1/2}$.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)

## Proof depends on

- [Squared $\ell^2$ norm as a sum of squared coordinates](../../function-spaces/rellich-kondrachov-theorem/norm-sq-eq-tsum.md): every coordinate has $|x_n-y_n|\le\|x-y\|_2$, so the coordinate constraints are closed and hence so is their intersection. The squared norm on the cube is bounded by $\sum_{n\ge1}1/n^2$.
- [Tail norm identity for $\ell^2$ truncation](../../function-spaces/rellich-kondrachov-theorem/norm-sub-lp-trunc-sq-eq.md): for every element of the cube the squared error after its first $N$ coordinates is at most $\sum_{n>N}1/n^2\le 1/N$, by comparison with $1/(n-1)-1/n$ for $n\ge2$.
- [Uniform coefficient tails of precompact Hilbert-space sets](uniform-coefficient-tails-of-precompact-hilbert-space-sets.md): these uniform tails in the standard basis and boundedness give precompactness. The cube equals its closure, so it is compact.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 9](https://www.math.ucdavis.edu/~hunter/book/ch9.pdf#page=16), §9.4, Example 9.18 on printed p. 230, after the proof of Theorem 9.17.
- Pinned Mathlib: [norm bound for coordinate evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Lp/lpSpace.lean#L598).

## Related topics

- [The Hilbert cube](../../../Topology/continua-infinite-dimensional/hilbert-cube/scottish-book-hilbert-cube.md): the topological Hilbert cube is presented there as a product; the compactness statement here concerns a particular subset with the ambient Hilbert norm.
