# Comparing left and right integrals in the full dual

Let $H$ be a Hopf algebra over a field $k$, with coproduct $\Delta(h)=\sum h_1\otimes h_2$
and antipode $S$. In the full linear dual $H^*=\operatorname{Hom}_k(H,k)$, a left integral
$\mu$ satisfies $\sum h_1\mu(h_2)=\mu(h)1$ for all $h\in H$, and a right integral
$\Lambda$ satisfies $\sum\Lambda(h_1)h_2=\Lambda(h)1$ for all $h\in H$.

Fix a nonzero left integral $\lambda$ and $a\in H$ with $\lambda(a)=1$. Put
$c=\sum\lambda(a_1)a_2$. Then for every left integral $\mu$, every right integral
$\Lambda$ and every $h\in H$,

$$
\mu(h)=\mu(a)\lambda(h),\qquad
\Lambda(h)=\Lambda(S(a))\lambda(ch).
$$

In particular, each of the two spaces of integrals has dimension at most one. The
formulas include the zero functionals and require no finite-dimensionality of $H$.

## Expansion

Establish how composition with the antipode interchanges the two integral conditions.
Compare values at $h$ and at $a$ using the left integral pairing, keeping the order of
multiplication in $ch$ fixed.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Linear map](../../../modules/linear-map.md)
- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md)
- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)

## Proof depends on

- [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md)
- [Separation in the second argument of a left integral pairing](left-integral-pairing.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)

## Sources

The comparison formulas are derived here. Left and right refer to integrals in the dual,
not to elements of the Hopf algebra.
