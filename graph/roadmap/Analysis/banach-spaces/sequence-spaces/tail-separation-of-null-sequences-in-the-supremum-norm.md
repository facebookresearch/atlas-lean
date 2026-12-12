# Tail separation of null sequences in the supremum norm

For every bounded complex sequence $a$, its distance in the supremum norm to the subspace of null sequences is $\operatorname{dist}(a,c_0(\mathbb N))=\inf_{b\in c_0(\mathbb N)}\|a-b\|_\infty=\limsup_{j\to\infty}|a_j|$. In particular $c_0(\mathbb N)$ is closed in $\ell^\infty(\mathbb N)$: when $a$ is not null, the right-hand side is a positive lower bound on the distance to every null sequence, even if some coordinates of $a$ are zero.

## Depends on

- [The subspace of null sequences in $\ell^\infty$](duals-of-p-and-c/c0-submodule.md): the linear subspace consists of bounded sequences with limit zero. The ambient norm is $\|a\|_\infty=\sup_j|a_j|$.
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md): we show that its complement is open for the supremum-norm metric.

## Proof depends on

- [Elements of $c_0$ tend to zero along the cofinite filter](duals-of-p-and-c/c0-tendsto-zero.md): write $L=\lim_{N\to\infty}\sup_{j>N}|a_j|=\limsup_j |a_j|$. The decreasing bounded tail suprema have this limit, and $L>0$ precisely when $a$ is not null. For any null $b$, take tail suprema in $|a_j|\le\|a-b\|_\infty+|b_j|$ and let $N$ tend to infinity. This gives $L\le\|a-b\|_\infty$.
- [The distance to a set is 1-Lipschitz](../../../Topology/metric-spaces/distance-to-a-set.md): the bound can be read exactly: the truncation $b^{(N)}$ agreeing with $a$ through index $N$ and zero thereafter is null and satisfies $\|a-b^{(N)}\|_\infty=\sup_{j>N}|a_j|$. Thus the infimum of the distances is $L$. If $L>0$ the open ball of radius $L$ about $a$ misses the subspace; these balls show the complement is open.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=28), AMS Graduate Studies in Mathematics 157 (2014), §0.2, printed p. 16, (0.28) and the example on closed subspaces immediately following the bounded-sequence example. The example states closedness and positive separation; the exact distance formula is deduced here by finite truncation.
