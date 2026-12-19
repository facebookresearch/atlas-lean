# Two interior fixed points force the identity on a proper simply connected plane domain

Let $U\subsetneq\mathbb C$ be a simply connected domain. If a holomorphic map $f:U\to U$ fixes two distinct points $p,q\in U$, then $f(z)=z$ for every $z\in U$. The conclusion need not hold when $U=\mathbb C$. The map is not assumed to be injective or surjective.

## Depends on

- [Is Plane Domain](../univalent-functions/hayman-problem694-source-formulation/is-plane-domain.md): $U$ is open and connected.
- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): simple connectivity is for $U$ with its subspace topology.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): $f$ is complex differentiable throughout $U$.

## Proof depends on

- [Riemann mapping theorem](../riemann-mapping-theorem/riemann-mapping-normalized.md) and [An injective holomorphic map is biholomorphic onto its image](../injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): choose a biholomorphism $\phi:U\to\mathbb D$ with $\phi(p)=0$. Its injectivity gives $c=\phi(q)\ne0$. Then $H=\phi\circ f\circ\phi^{-1}$ is a holomorphic disc self-map fixing $0$ and $c$.
- [Schwarz lemma: a holomorphic map f of the unit disc into itself with f(0) = 0 satisfies |f(z)| ≤ |z| for every z in the disc](schwarz-lemma.md): throughout the disc, $|H(z)|\le |z|$. Thus $H(z)/z$ is bounded by one off zero.
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/differentiable-on-iterate-dslope.md): since $H(0)=0$, the first divided difference at zero extends that quotient holomorphically by $H'(0)$. The bound still holds there by continuity.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): the quotient takes the value $H(c)/c=1$ at an interior point. It attains its maximum modulus there and is therefore identically one. This gives $H(z)=z$ and hence $f(z)=z$. For the whole plane, $z\mapsto z^2$ fixes $0$ and $1$ but not $2$.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=159), v1.10 (November 5, 2026), §6.3. The fixed-point assertion and the whole-plane counterexample are posed as an exercise in Exercise 6.3.5(a)–(b), printed p. 159. For the normalization at a prescribed point see Theorem 6.3.1, p. 156; for the equality case of Schwarz’s lemma and its quotient argument see Lemma 3.5.1, pp. 86–87.
