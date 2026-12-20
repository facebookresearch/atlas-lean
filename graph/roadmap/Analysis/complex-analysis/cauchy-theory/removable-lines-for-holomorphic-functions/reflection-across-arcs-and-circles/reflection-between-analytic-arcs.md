# Reflection from one real-analytic boundary arc to another

Let $U\subseteq\mathbb C$ be open and $C\subseteq\partial U$ a real-analytic arc. Take an injective holomorphic chart $\varphi$ on a plane domain $V$, with $V\cap\mathbb R=(a,b)$ and $\varphi((a,b))=C$. Write $V_+$ and $V_-$ for the portions of $V$ above and below the real axis. Assume $\varphi(V_+)\subseteq U$ and $\varphi(V_-)\cap U=\varnothing$. If $f:U\cup C\to\mathbb C$ is continuous, holomorphic on $U$, and maps $C$ into a real-analytic arc $D$, then for some open neighborhood $W$ of $C$ there is a holomorphic $F:U\cup W\to\mathbb C$ equal to $f$ on $U\cup C$.

## Depends on

- [A real-analytic plane arc and its two sides](real-analytic-boundary-arc.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Boundary of a subset](../../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Proof depends on

- [An injective holomorphic map is biholomorphic onto its image](../../../geometric-function-theory/injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): the target and source charts have holomorphic inverses on their images.
- [Conjugate reflection on a symmetric plane domain](local-real-axis-reflection.md): straighten the two arcs, shrink to a symmetric source neighborhood, reflect the resulting real-valued trace, and undo the coordinate changes.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the chart compositions are holomorphic.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §10.1, Corollary 10.1.3 and proof, p. 222.
