# Separation in the second argument of a left integral pairing

Let $H$ be a Hopf algebra over a field $k$, with coproduct $\Delta(h)=\sum h_1\otimes h_2$,
counit $\varepsilon$ and antipode $S$. Let $\lambda:H\to k$ be a nonzero linear functional
such that $\sum h_1\lambda(h_2)=\lambda(h)1$ for all $h\in H$.

For all $x,y\in H$,

$$
\sum y_1\lambda(xy_2)=\sum S(x_1)\lambda(x_2y).
$$

The linear map from $H$ to its full linear dual that sends $y$ to the functional
$x\mapsto\lambda(xy)$ is injective. In other words, if $\lambda(xy)=0$ for every $x\in H$,
then $y=0$. There is no restriction on the dimension of $H$.

## Expansion

Separate the coproduct identity from the kernel calculation. For the latter, isolate the
second factors of a finite tensor expression for $\Delta(y)$ with independent first factors,
then determine the counit on the kernel.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Linear map](../../../modules/linear-map.md)
- [Hopf algebra over a commutative semiring](../unipotence-from-commuting-degree-one-elements/hopf-algebra.md)
- [The co-Frobenius condition in terms of integrals in the dual](integrals-in-the-linear-dual.md)

## Proof depends on

- [Kernel of a linear map as a submodule of its source](../../../modules/kernel-linear-map.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)
- [Every vector space has a basis](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Sources

The identity and separation statement are derived here, with the left integral convention
of the page on integrals in the dual.
