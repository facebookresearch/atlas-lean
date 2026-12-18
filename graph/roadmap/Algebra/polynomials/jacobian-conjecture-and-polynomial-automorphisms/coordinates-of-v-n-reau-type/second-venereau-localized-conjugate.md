# The determinant-one localized conjugate for the second Vénéreau polynomial

Let $x,y,z,u$ be independent indeterminates over $\mathbb C$, and put $S=\mathbb C[x,x^{-1}]$, the ring of Laurent polynomials in $x$. Set $p=yu+z^2$, $v=xz+yp$, and $w=x^2u-2xzp-yp^2$, and let $\psi=(y,v/x,w/x^2)$ be the corresponding invertible polynomial map over $S$. Compose polynomial maps by applying the rightmost map first, and set

$$
\Phi=\psi^{-1}\circ (y,z-\tfrac12 x^3u,u)\circ (y+x^3z,z,u)\circ\psi.
$$

Then $\Phi$ is an invertible polynomial map over $S$ with first component $y+x^2v$ and Jacobian determinant $1$ in the variables $y,z,u$.

## Depends on

- [The localized Vénéreau change of variables](localized-venereau-change.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md)
- [Jacobian determinant of a polynomial endomorphism](../jacobian-det.md)

## Proof depends on

None.

## Sources

- Drew Lewis, "Vénéreau-type polynomials as potential counterexamples", Journal of Pure and Applied Algebra 217 (2013), 946–957, doi:10.1016/j.jpaa.2012.09.018; arXiv:1007.2230v3, §3, proof of Theorem 5, equation (11) with m = 2, p. 4.
