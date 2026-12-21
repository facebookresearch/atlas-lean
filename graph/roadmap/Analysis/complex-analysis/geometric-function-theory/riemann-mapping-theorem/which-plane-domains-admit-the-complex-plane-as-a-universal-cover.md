# Which plane domains admit the complex plane as a universal cover?

A nonempty plane domain $V$ admits a holomorphic universal covering map from $\mathbb C$ if and only if $\mathbb C\setminus V$ has at most one point. For $V=\mathbb C$ the identity works; for $V=\mathbb C\setminus\{a\}$ a covering map is $z\mapsto a+e^z$.

Suppose instead that $V$ omits at least two points and that $q:W\to V$ is a holomorphic universal covering map from a plane domain $W$. Then $W$ is biholomorphic to the open unit disc. In this statement a holomorphic covering is onto and every target point has a neighborhood over which each sheet maps biholomorphically; the covering is universal when its source is simply connected.

## Depends on

- [Simply connected space](../../../../Topology/algebraic-topology/simply-connected-spaces/simply-connected.md): the source of a universal covering is simply connected.
- [Universal Cover](../../../../Topology/algebraic-topology/covering-spaces-and-quotient-coverings/universal-cover.md): the underlying covering is topological; for the holomorphic covering its local sheet maps and their inverses are holomorphic.
- [Biholomorphic maps between open sets of the plane](is-biholomorphic-on.md): the equivalence of the source domains has a holomorphic inverse.
- [Open unit disc](unit-disk.md): the disc is open and has radius one.

## Proof depends on

- [Little Picard theorem](../../cauchy-theory/isolated-singularities-laurent-series-and-residues/great-picard-theorem/little-picard.md): a holomorphic covering of $V$ by the plane is a nonconstant entire function, since it maps onto the nonempty open set $V$. Its omitted values are precisely the points outside $V$.
- [The complex exponential is holomorphic and equal to its own derivative](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): the translated exponential is holomorphic. Its source, like that of the identity covering, is simply connected: a straight-line contraction shrinks every loop in the plane.
- [Exponential sheaf sequence and the first Chern class](../../../../AlgebraicGeometry/hodge-theory/algebraic-cycles-and-lefschetz/exponential-sheaf-sequence-and-first-chern-class.md): on a disc $D$ about a point of $V=\mathbb C\setminus\{a\}$ avoiding $a$, choose a holomorphic logarithm $L$ of $w-a$. The inverse sheets are the images of $L+2\pi i k$, $k\in\mathbb Z$. At each $w$ these are all the logarithms of $w-a$; the images are open (the inverse maps have nonzero derivative) and disjoint (apply the exponential and then compare the integer shifts). Thus the entire preimage of $D$ is evenly covered.
- [Riemann mapping theorem](riemann-mapping-normalized.md): if $V$ omits at least two points, Picard rules out $W=\mathbb C$. The given $W$ is a nonempty simply connected proper plane domain, so a Riemann map takes it bijectively onto the disc.
- [An injective holomorphic map is biholomorphic onto its image](../injective-holomorphic-maps/is-biholomorphic-on-image-of-inj-on.md): the bijective Riemann map has a holomorphic inverse, giving the claimed biholomorphism.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=229), v1.10 (November 5, 2026), §10.2, paragraph between Corollaries 10.2.15 and 10.2.16, p. 229; the covering convention and the exponential example are Definition 10.2.7 and Example 10.2.9 on [p. 226](https://www.jirka.org/ca/ca.pdf#page=226). The paragraph invokes little Picard and the Riemann mapping theorem and states, without proving, existence of universal covers. The disc conclusion here concerns a given universal cover whose source is a plane domain.
- The pinned [covering theorem for the exponential](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CoveringMap.lean#L45-L47) supplies the topological covering in the example $a=0$, not the classification of target domains.
