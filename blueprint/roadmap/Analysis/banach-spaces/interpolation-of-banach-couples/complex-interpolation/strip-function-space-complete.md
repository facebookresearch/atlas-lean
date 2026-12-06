# Completeness of the strip-function space

For a compatible complex Banach couple $A=(A_0,A_1)$, the space $\mathcal F(A)$
with its two-boundary-supremum norm is a Banach space.

## Proof sketch

Let $(f_n)$ be a sequence in $\mathcal F(A)$ with
$\sum_n\|f_n\|_{\mathcal F(A)}<\infty$. Three-lines, using the contractive inclusions
$A_j\to A_0+A_1$, gives uniform convergence of the series on the closed strip in
the complete Banach sum. The two boundary series converge uniformly in their
respective $A_j$-norms, and their limits agree with the traces of the sum.
Uniform limits preserve continuity and vanishing at infinity on those boundaries,
and the locally uniform limit in the Banach sum is holomorphic on the open strip.
Thus the limit belongs to $\mathcal F(A)$ and the series converges in its boundary
norm. The absolute-series criterion then gives completeness.

## Depends on

- [Calderón’s strip-function space](strip-function-space.md)

## Proof depends on

- [Completeness of the Banach sum](../banach-couple-sum-complete.md)
- [Hadamard three-lines inequality in a normed complex space](three-lines.md)

## Sources

- Jöran Bergh and Jörgen Löfström, Interpolation Spaces: An Introduction, Springer-Verlag, 1976 — [checked edition](https://www.math.chalmers.se/~bergh/Interpolation.pdf), Lemma 4.1.1 and proof, printed pp. 87–88.
