# Gluing local complexifications on products of conjugate polydiscs

Let $U\subseteq\mathbb C^n$ be a domain and $f:U\to\mathbb C$ real-analytic. Suppose open polydiscs $P_i\subseteq U$ cover $U$. For each $i$, suppose we have a holomorphic function $F_i$ on $P_i\times P_i^*$ satisfying $F_i(z,\bar z)=f(z)$ for $z\in P_i$, where $P_i^*=\{\bar z:z\in P_i\}$ and conjugation is coordinatewise.

The $F_i$ agree on every overlap of their product domains, including at points off the conjugate diagonal. Thus

$$V=\bigcup_i (P_i\times P_i^*)$$

is a connected open neighborhood of $\{(z,\bar z):z\in U\}$ on which the $F_i$ give a single holomorphic function. This choice of $V$ uses the polydiscs where the local extensions are defined; it need not contain every pair in $U\times U^*$, where $U^*=\{\bar z:z\in U\}$.

## Depends on

- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): use real analyticity of the real and imaginary parts in the underlying real coordinates. The local holomorphic extensions of this same function are given.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each polydisc is a product of positive-radius open discs; conjugating a disc conjugates its center and leaves its radius unchanged.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): the neighborhoods are products in the two independent complex variables.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy on these products uses complex derivatives in the doubled space.

## Proof depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md)
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md)

## Expansion

- Uniqueness on the conjugate diagonal: a holomorphic function on a connected open subset of $\mathbb C^n\times\mathbb C^n$ that meets $\{(z,\bar z)\}$ and vanishes there vanishes identically (Lebl, Lemma 3.1.4, pp. 106–107).
- Open polydiscs with finite polyradii, and convexity of an intersection of finitely many of them.
- The union of a connected set $C$ and of connected sets that each meet $C$ is connected.
- Holomorphic functions that agree on the overlaps of an open cover define one holomorphic function on the union.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=107), v4.5 (December 9, 2026), §3.1, p. 107: the setting of complexified functions evaluated at $(z,\bar z)$ on the product of a polydisc and its conjugate polydisc, immediately before Proposition 3.1.5. The main result is derived here.
