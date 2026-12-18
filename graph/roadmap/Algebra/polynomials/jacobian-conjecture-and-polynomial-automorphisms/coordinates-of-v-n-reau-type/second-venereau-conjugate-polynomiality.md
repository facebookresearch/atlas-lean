# Polynomiality of the second Vénéreau conjugate

Let $x,y,z,u$ be independent indeterminates over $\mathbb C$. Set $R=\mathbb C[x]$ and $S=\mathbb C[x,x^{-1}]$, the ring of Laurent polynomials in $x$. Set $p=yu+z^2$, $v=xz+yp$, and $w=x^2u-2xzp-yp^2$, and let $\psi=(y,v/x,w/x^2)$ be the corresponding invertible polynomial map over $S$. With composition acting rightmost first, set

$$
\Phi=\psi^{-1}\circ (y,z-\tfrac12 x^3u,u)\circ (y+x^3z,z,u)\circ\psi.
$$

Each of the three components of $\Phi$ belongs to $R[y,z,u]$.

## Depends on

- [The localized Vénéreau change of variables](localized-venereau-change.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md)

## Proof depends on

- [A polynomiality criterion for the scaled Vénéreau conjugate](scaled-venereau-polynomiality.md)

## Sources

- Drew Lewis, "Vénéreau-type polynomials as potential counterexamples", Journal of Pure and Applied Algebra 217 (2013), 946–957, doi:10.1016/j.jpaa.2012.09.018; arXiv:1007.2230v3, §3, equations (11)–(12), p. 4, and §4, proof of Theorem 13 with Q₁ = 0 and Q₂ = 1, pp. 8–9.
