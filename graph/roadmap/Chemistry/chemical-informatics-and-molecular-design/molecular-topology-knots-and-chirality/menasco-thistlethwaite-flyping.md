# Menasco-Thistlethwaite Flyping Theorem

Two reduced alternating diagrams of the same prime link are related by a finite sequence of flypes; this proves Tait's flyping conjecture and classifies alternating links through their diagrams.

A link diagram on $S^2$ is a regular projection of a tame link in $S^3$ with over/under information at its finitely many crossings, and diagrams are considered up to orientation-preserving homeomorphisms of $S^3$ that carry the projection sphere $S^2$ to itself, possibly exchanging its two sides; besides isotopy of $S^2$, this identifies a diagram with the one obtained by turning it over, that is, reflecting the projection and switching every crossing. A diagram is alternating if crossings alternate between over and under along every component, connected if its projection is connected, and reduced if it has no nugatory crossing. A flype is the move on a diagram that contains a tangle $T$ adjacent to a single crossing: it rotates $T$ by $\pi$ about the axis through that crossing and transfers the crossing to the other side of $T$, producing a diagram of the same link. A link is prime if it is non-split and not a nontrivial connected sum. Links are considered up to ambient isotopy in $S^3$.

**Theorem.** Let $D_1$ and $D_2$ be connected, reduced, alternating diagrams on $S^2$ of prime links $L_1$ and $L_2$. Then $L_1$ and $L_2$ are isotopic if and only if $D_1$ can be transformed into $D_2$ by a finite sequence of flypes.

Since a flype preserves alternation, reducedness and every crossing sign, two reduced alternating diagrams of the same prime oriented link have the same number of crossings and the same writhe, and the flype orbit of any one reduced alternating diagram is finite and computable.

## Context

Flyping equivalence turns the classification of alternating molecular knots and links, such as most low-crossing synthetic knots and catenanes, into a finite combinatorial problem on drawings. It also decides chirality of prime alternating links diagrammatically.

## Depends on

None.

## Proof depends on

- [Kauffman-Murasugi-Thistlethwaite Alternating Crossing Number Theorem](murasugi-kauffman-thistlethwaite-crossing.md)

## Expansion

The proof places a closed incompressible or meridionally incompressible surface relative to an alternating diagram in standard position with respect to crossing balls, following Menasco's earlier work, and analyzes how a homeomorphism of link complements carries the two checkerboard surfaces of $D_1$ to surfaces in standard position for $D_2$. Flype circles are identified as the circles that meet the diagram in exactly four points bounding tangles, and one shows that the two diagrams agree after flypes along these circles. Polynomial invariants enter to show that reduced alternating diagrams of the same link have equal crossing number and writhe, which constrains the geometric matching. Prerequisites are Menasco's crossing-ball standard position for surfaces in alternating link complements, the primeness and non-splitness criteria for alternating diagrams, the crossing number theorem, invariance of writhe of reduced alternating diagrams via the Kauffman polynomial, and a combinatorial analysis of flype circles.

## Sources

- [W. Menasco, M. Thistlethwaite, The classification of alternating links, Annals of Mathematics 138 (1993) 113-171](https://doi.org/10.2307/2946636)
