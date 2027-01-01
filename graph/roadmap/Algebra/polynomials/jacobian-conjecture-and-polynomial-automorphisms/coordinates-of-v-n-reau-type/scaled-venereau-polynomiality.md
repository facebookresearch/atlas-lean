# A polynomiality criterion for the scaled Vénéreau conjugate

Let $x,y,z,u$ be independent indeterminates over $\mathbb C$. Put $R=\mathbb C[x]$, $A=R[y,z,u]$, and $S=\mathbb C[x,x^{-1}]$, the ring of Laurent polynomials in $x$. Set $p=yu+z^2$, $v=xz+yp$, and $w=x^2u-2xzp-yp^2$. Let $\psi=(y,v/x,w/x^2)$ be the corresponding invertible polynomial map over $S$, and put $\widetilde\psi=(y,xz,x^2u)\circ\psi$, with compositions applying the rightmost map first. Let $\alpha$ be an invertible polynomial map over $R$ whose component tuple reduces to $(y,z,u)$ modulo $xA$. Write $p\circ\alpha$ for the evaluation of $p$ on that tuple. If

$$
p\circ\alpha-p\in xpA+x^3A,
$$

then $\widetilde\psi^{-1}\circ\alpha\circ\widetilde\psi$, with $\alpha$ viewed over $S$ by inverting $x$, has all three components in $A$.

## Depends on

- [The localized Vénéreau change of variables](localized-venereau-change.md)
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md)
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md)
- [Induced map on localizations away from an element](../../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-away-from-an-element-and-prime-avoi/exists-ring-hom-away-comp-eq.md)

## Proof depends on

None.

## Sources

- Drew Lewis, "Vénéreau-type polynomials as potential counterexamples", Journal of Pure and Applied Algebra 217 (2013), 946–957, doi:10.1016/j.jpaa.2012.09.018; arXiv:1007.2230v3, §3, equation (12), p. 4, and the polynomiality calculation in the converse of Theorem 7(2) with F = 0, pp. 7–8.
