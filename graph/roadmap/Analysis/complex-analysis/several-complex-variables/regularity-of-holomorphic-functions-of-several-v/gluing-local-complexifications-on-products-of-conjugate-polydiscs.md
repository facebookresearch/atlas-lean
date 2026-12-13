# Gluing local complexifications on products of conjugate polydiscs

Let $U\subseteq\mathbb C^n$ be a domain and $f:U\to\mathbb C$ real-analytic. Suppose open polydiscs $P_i\subseteq U$ cover $U$. For each $i$, suppose we have a holomorphic function $F_i$ on $P_i\times P_i^*$ satisfying $F_i(z,\bar z)=f(z)$ for $z\in P_i$, where $P_i^*=\{\bar z:z\in P_i\}$ and conjugation is coordinatewise.

The $F_i$ agree on every overlap of their product domains, including at points off the conjugate diagonal. Thus

$$V=\bigcup_i (P_i\times P_i^*)$$

is a connected open neighborhood of $\{(z,\bar z):z\in U\}$ on which the $F_i$ give a single holomorphic function. This choice of $V$ uses the polydiscs where the local extensions are defined; it need not contain every pair in $U\times U^*$.

## Depends on

- [Real-analytic functions on open subsets of $\mathbb{R}^n$](../../../potential-theory/regularity-of-harmonic-functions/real-analytic-function.md): use real analyticity of the real and imaginary parts in the underlying real coordinates. The local holomorphic extensions of this same function are given.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each polydisc is a product of positive-radius open discs; conjugating a disc conjugates its center and leaves its radius unchanged.
- [Product topology](../../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): the neighborhoods are products in the two independent complex variables.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy on these products uses complex derivatives in the doubled space.

## Proof depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): put $O=P_i\cap P_j$. The product overlap is exactly $O\times O^*$. If it is nonempty, $O$ is convex as an intersection of polydiscs, so the product is connected and contains $(a,\bar a)$ for every $a\in O$. Likewise the diagonal image of the connected set $U$ is connected, and each connected product patch meets that image. A separation of $V$ would put the entire diagonal and therefore every patch on the same side.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): fix $a\in O$ and consider the difference $H=F_i-F_j$. In the invertible complex linear coordinates $(u,v)\mapsto(u+iv,u-iv)$ the conjugate diagonal is the real coordinate slice. Choose a small polydisc about $(\operatorname{Re}a,\operatorname{Im}a)$ mapping into the overlap. The pullback of $H$ vanishes on its product of real intervals. Holding the other coordinates real, the one-variable identity theorem gives vanishing on the whole first coordinate disc. With that coordinate now arbitrary, do the same in the next disc. After all $2n$ steps the difference vanishes on an open neighborhood of $(a,\bar a)$.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): the difference is holomorphic on the connected open product overlap and vanishes on a nonempty open subset, so it vanishes throughout the overlap.
- [Holomorphic coefficient sheaf condition](../../../../AlgebraicGeometry/not-yet-classified/harmonic-holomorphic-modules/holomorphic-coefficient-sheaf-condition.md): pairwise agreement makes the definition $F=F_i$ on each patch independent of the patch, and it is holomorphic there. This gives the holomorphic function on their union.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=107), v4.5 (December 9, 2026), §3.1, the product polydiscs immediately before Proposition 3.1.5 on p. 107 and uniqueness on the conjugate diagonal in Lemma 3.1.4, pp. 106–107. For the union-of-polydiscs gluing argument in real-slice coordinates see the proof of [Proposition 3.1.3, p. 105](https://www.jirka.org/scv/scv.pdf#page=105); Remark 3.1.6, p. 108 distinguishes the extension domain from the full product. The overlap calculation here makes the matching step explicit in conjugate coordinates.
