---
declaration: theorem
---

# Projection onto complex-linear bounded operators

For a complex normed space $E$, let $Jx=ix$ on its underlying real space. The real-linear map $P(T)=(T-JTJ)/2$ on $B_{\mathbb R}(E_{\mathbb R})$ is a contractive projection. Its range, with the operator norm, is the underlying real space of the complex-linear bounded endomorphisms of $E$.

## Proof sketch

The map $T\mapsto-JTJ$ is an isometric involution; averaging it with the identity gives the projection. Its fixed points commute with $J$, which is equivalent to complex linearity by writing a scalar in real and imaginary parts. Real and complex operator norms test the same normed vectors. This proof needs no inner product or completeness.

## Depends on

- [Bounded linear operators between normed spaces](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/bounded-linear-operator.md)
- [Normed vector space](../../../../normed-spaces/normed-space.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Complex main construction, printed pp89–108; the stated field/corner consequence is derived here by the explicit comparison proof.
