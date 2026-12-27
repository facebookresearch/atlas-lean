# Integration by parts for interior smooth functions against whole-space tests

**Lemma (Kinnunen, §1.9, Theorem 1.25, proof, p. 23).** Let $\Omega\subseteq\mathbb R^n$ be open, let $v\in C_c^\infty(\Omega)$, and let $\varphi\in C_c^\infty(\mathbb R^n)$. Here $C_c^\infty$ denotes the smooth functions with compact support in the indicated open set. For each $j=1,\ldots,n$, writing $\partial_j$ for the classical derivative in coordinate $j$, one has

$$
-\int_\Omega v\,\partial_j\varphi\,dx=\int_\Omega (\partial_j v)\,\varphi\,dx.
$$

The support condition that permits integration by parts over $\Omega$ is on $v$; the restriction of $\varphi$ to $\Omega$ need not have compact support in $\Omega$.

## Depends on

- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.9, Theorem 1.25, proof, p. 23](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=26) (the integration-by-parts identity for a compactly supported smooth approximant and a whole-space test function).
