# The image of a global inverse branch of a holomorphic cover

Let $p:E\to B$ be a holomorphic covering map of nonempty plane domains: each point of $B$ has a neighborhood whose preimage splits into disjoint open sheets, each mapped biholomorphically onto that neighborhood. Suppose that a global holomorphic inverse branch $g:B\to E$ has already been obtained, so $p(g(w))=w$ for every $w\in B$. Its image is the fixed-point set

$$g(B)=\{z\in E:g(p(z))=z\}.$$

This set is both open and closed **in $E$**. Consequently $g(B)=E$, and $p$ and $g$ are inverse biholomorphisms. The existence of the global branch is a hypothesis, not a consequence of choosing an inverse on just one sheet.

## Depends on

- [Is Plane Domain](../../../not-yet-classified/hayman-problem694-source-formulation/is-plane-domain.md): both domains are open connected subsets of the complex plane.
- [Biholomorphic maps between open sets of the plane](../riemann-mapping-theorem/is-biholomorphic-on.md): the maps on the local sheets have holomorphic inverses; the conclusion makes one inverse valid on all of the covering domain.

## Proof depends on

- [A function on a nonempty set has a left inverse if and only if it is injective](../../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/one-sided-inverses.md): $p$ is a left inverse of $g$, so $g$ is injective. If $z=g(w)$ then $g(p(z))=g(w)=z$; if $g(p(z))=z$ then $z$ is the image of $p(z)\in B$. This proves the fixed-point identity without assuming $p$ injective.
- [The image of an open set under an injective holomorphic map is open](is-open-image-of-inj-on.md): the injective holomorphic map $g$ on the open set $B$ has open image in the plane, hence also in $E$.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): the function $z\mapsto g(p(z))-z$ is continuous on $E$. Its zero set is closed relative to $E$ and equals $g(B)$ by the identity above.
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the image is nonempty. If its complement in $E$ were nonempty, these two relatively open sets would separate $E$. Thus every $z\in E$ is fixed by $g\circ p$, which gives the second inverse identity.

## Related topics

- [Is Clopen range](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/is-clopen-range.md): this concerns the range of a covering projection in its base. The image considered here is instead that of a right inverse in the covering domain.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=229), v1.10 (November 5, 2026), §10.2, proof of Corollary 10.2.15, printed p. 229, after monodromy gives the global branch. The covering-map convention is Definition 10.2.7, p. 226.
