# The quadratic relation for Frobenius on an elliptic curve

Let $p$ be prime, $n\ge 1$ an integer, $q=p^n$ and $E$ an elliptic curve over
$\mathbb F_q$. Write $\pi_q$ for the endomorphism that raises both affine
coordinates to the $q$th power and fixes the origin. Put

$$
t=q+1-\#E(\mathbb F_q),\qquad P_E(T)=T^2-tT+q\in\mathbb Z[T].
$$

Then $P_E$ annihilates $\pi_q$ in the ring $\operatorname{End}(E)$ of
geometric endomorphisms of $E$:

$$
\pi_q^2-[t]\circ\pi_q+[q]=0.
$$

Here addition is pointwise, powers use composition, $[a]$ is multiplication
by the integer $a$, and $0$ is the constant map to the origin. The identity
is one of morphisms, not just of maps on the finite group $E(\mathbb F_q)$.

## Depends on

- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)
- [Isogenies of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), including the zero and multiplication maps
- [Composition of isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md)
- [Frobenius factorization](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md), for the relative Frobenius maps and the identification $E^{(q)}=E$

## Proof depends on

- [The $q$th power fixes each element of $\mathbb F_q$](../../../../FieldTheory/finite-fields/structure-of-finite-fields/every-element-is-a-root-of-x-pow-q-sub-x.md), for $E(\mathbb F_q)\subseteq\ker([1]-\pi_q)$
- [The polynomial root bound](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md), for the converse: $X^q-X$ already has $q$ distinct roots in $\mathbb F_q$, so any fixed affine coordinates in $\overline{\mathbb F}_q$ belong to $\mathbb F_q$; the point at infinity is rational
- [Multiplicativity of isogeny degrees](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-is-multiplicative.md), including inseparable degrees when factoring out the first relative Frobenius
- [Degree of multiplication by an integer](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md), for the separable identity map of degree one
- [Kernel order and separable degree](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/kernel-order-equals-separable-degree.md), applied to $[1]-\pi_q$
- [The dual isogeny](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md), for the products with the duals of $\pi_q$ and $[1]-\pi_q$
- [Rules for dual isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/properties-of-the-dual-isogeny.md), in particular additivity

## Sources

- ATLAS, *Supersingular curves have small embedding degree* (`af_2b9579a8f8d1a1b35d87e9d0`), Expansion, for the endomorphism relation.
- ATLAS, [Supersingularity and divisibility of the Frobenius trace](../hasse-invariant-and-the-legendre-curve/supersingular-iff-frobenius-trace-divisible.md), Proof sketch through the calculation of $\pi_q+\widehat{\pi}_q$. Its reference for the trace and dual is Joseph H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., Springer, 2009, proof of Theorem V.4.1(a), p. 150 (not read; unverified).
