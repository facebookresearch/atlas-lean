# Quotient stack of a smooth groupoid or smooth group scheme is algebraic

For any smooth groupoid $(U, R, s, t, c)$ in algebraic spaces over $S$—and in particular for any action of a smooth group scheme $G$ over $B$ on a scheme or algebraic space $X$ over $B$—the quotient stack $[U/R]$ (respectively $[X/G]$) is an algebraic stack with smooth surjective presentation $U \to [U/R]$.

Let $S$ be a scheme contained in $\mathrm{Sch}_{\mathrm{fppf}}$, and let $(U, R, s, t, c)$ be a groupoid in algebraic spaces over $S$.

**Theorem.**

1. (**Representable diagonal**) For every groupoid $(U, R, s, t, c)$ in algebraic spaces over $S$ (with no smoothness assumption on $s, t$), the diagonal $\Delta \colon [U/R] \to [U/R] \times_S [U/R]$ is representable by algebraic spaces.
2. (**Smooth presentation and algebraicity**) If the source and target morphisms $s, t \colon R \to U$ are smooth, then the canonical quotient $1$-morphism $\mathcal{S}_U \to [U/R]$ is representable by algebraic spaces, surjective, and smooth. Consequently, $[U/R]$ is an algebraic stack over $S$.
3. (**Smooth group scheme quotients**) In particular, if $G \to B$ is a smooth group scheme (or smooth group algebraic space) acting on an algebraic space $X \to B$, then the action groupoid $(X, G \times_B X, \mathrm{pr}_2, a, c)$ is smooth, so the quotient stack $[X/G]$ is an algebraic stack with smooth surjective atlas $X \to [X/G]$.

## Depends on

- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Equivalence of the group quotient stack with the stack of equivariant torsors](../fibered-categories-and-stacks/group-quotient-stack-and-torsor-description.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Is Artin Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](../fibered-categories-and-stacks/quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Characterizations of representable diagonals for categories fibered in groupoids](representable-diagonal-characterizations-for-stacks.md)
- [Étale-local representability bootstrap for algebraic spaces](../algebraic-spaces/etale-local-representability-bootstrap-for-algebraic-spaces.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 04WZ](https://stacks.math.columbia.edu/tag/04WZ)) and Lemma ([Tag 04X0](https://stacks.math.columbia.edu/tag/04X0)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, Proposition 8.3.1.
