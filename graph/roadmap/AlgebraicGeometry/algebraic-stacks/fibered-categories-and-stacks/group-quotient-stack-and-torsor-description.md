# Equivalence of the group quotient stack with the stack of equivariant torsors

For an action $a \colon G \times_B X \to X$ of a group algebraic space $G$ over $B$ on an algebraic space $X$ over $B$, the quotient stack $[X/G]$ is canonically equivalent to the stack $[[X/G]]$ of fppf $G$-torsors equipped with $G$-equivariant morphisms to $X$.

Let $S$ be a scheme, let $B$ be an algebraic space over $S$, let $(G, m)$ be a group algebraic space over $B$, and let $a \colon G \times_B X \to X$ be an action of $G$ on an algebraic space $\pi \colon X \to B$. Let $[X/_p G] := [X /_p (G \times_B X)]$ denote the pre-quotient category fibered in groupoids of the action groupoid $(X, G \times_B X, s = \mathrm{pr}_2, t = a, c)$, and let $[X/G]$ be its stackification. Define the category $[[X/G]] \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ whose objects over a scheme $U$ are quadruples $(U, b, P, \varphi)$ where $b \colon U \to B$ is an $S$-morphism, $P$ is an fppf $G_U$-torsor over $U$ (with $G_U = U \times_{b, B} G$), and $\varphi \colon P \to X$ is a $G$-equivariant morphism of sheaves over $B$.

**Theorem.** Up to standard size replacement, $[[X/G]] \to (\mathrm{Sch}/S)_{\mathrm{fppf}}$ is a stack in groupoids, and the functor $[X/_p G] \to [[X/G]]$ sending $(U, x)$ to the trivial $G_U$-torsor $(U, \pi \circ x, G_U, g \mapsto a(g, x))$ induces a canonical equivalence of stacks in groupoids

$$[X/G] \xrightarrow{\;\sim\;} [[X/G]]$$

over $(\mathrm{Sch}/S)_{\mathrm{fppf}}$.

## Depends on

- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Algebraic Space Over](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/algebraic-space-over.md)
- [Torsor](../../group-schemes/torsors-and-quotients/group-torsor-geometry/torsor.md)
- [Quotient Object](../../group-schemes/torsors-and-quotients/group-torsor-geometry/quotient-object.md)

## Proof depends on

- [Quotient stack of a groupoid in algebraic spaces and its 2-coequalizer property](quotient-stack-of-a-groupoid-and-two-coequalizer.md)
- [Stackification of categories fibered in groupoids](stackification-of-categories-fibered-in-groupoids.md)
- [Torsor](../../group-schemes/torsors-and-quotients/group-torsor-geometry/torsor.md)
- [Associated Bundle](../../group-schemes/torsors-and-quotients/group-torsor-geometry/associated-bundle.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Section ([Tag 04UV](https://stacks.math.columbia.edu/tag/04UV)), Lemma ([Tag 0370](https://stacks.math.columbia.edu/tag/0370)), and Proposition ([Tag 04WM](https://stacks.math.columbia.edu/tag/04WM)).
- M. Olsson, [*Algebraic Spaces and Stacks*](https://doi.org/10.1090/coll/062), AMS Colloquium Publications 62, 2016, §8.1.12.
