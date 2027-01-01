# Multiplication by p factors through the Frobenius

Let $E$ be an elliptic curve over a field $k$ of characteristic $p>0$, let $E^{(p)}$ be the elliptic curve whose Weierstrass coefficients are those of $E$ raised to the power $p$, and let $\pi\colon E\to E^{(p)}$, $(x:y:z)\mapsto(x^p:y^p:z^p)$, be the $p$-power [Frobenius isogeny](frobenius-factorization-of-an-isogeny.md). Then there is an [isogeny](isogeny-of-elliptic-curves.md) $V\colon E^{(p)}\to E$ with

$$
[p]_E=V\circ\pi ,\qquad \deg V=p .
$$

The isogeny $V$ is unique. It is taken over an algebraic closure of $k$; the statement says nothing about a smaller field of definition.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)
- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](frobenius-factorization-of-an-isogeny.md), for $E^{(p)}$ and $\pi$.

## Proof depends on

- [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](frobenius-factorization-of-an-isogeny.md)
- [Multiplication by m has degree m squared](degree-of-multiplication-by-m.md)
- [Degrees of isogenies multiply under composition](degree-is-multiplicative.md)

## Expansion

A good expansion states on its own page that the $p^n$-power Frobenius of $E$ is the $p^{n-1}$-power Frobenius of $E^{(p)}$ after the $p$-power Frobenius of $E$.

## Related topics

- [The Verschiebung of an abelian variety over $\mathbb{F}_p$](../../../abelian-varieties/abelian-verschiebung/verschiebung.md): the same factorization for abelian varieties over the field with $p$ elements

## Sources

- ATLAS, [In positive characteristic, every nonzero isogeny is a separable isogeny after a power of Frobenius](frobenius-factorization-of-an-isogeny.md), for the Frobenius isogeny only. The statement and its proof are derived here.
