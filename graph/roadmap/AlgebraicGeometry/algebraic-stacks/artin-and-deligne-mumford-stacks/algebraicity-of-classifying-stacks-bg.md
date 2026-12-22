# Algebraicity of classifying stacks BG for flat finitely presented group spaces

For a group algebraic space $G$ over an algebraic space $B$, the classifying stack $BG = [B/G]$ is an algebraic stack if and only if the structure morphism $G \to B$ is flat and locally of finite presentation.

Let $S$ be a scheme, let $B$ be an algebraic space over $S$, and let $G$ be a group algebraic space over $B$ acting trivially on $B$.

**Theorem (Characterization of algebraic classifying stacks).** The classifying stack $BG = [B/G]$ is an algebraic stack over $S$ if and only if $G \to B$ is flat and locally of finite presentation (`Tag 06PL`).

More generally (`Tag 06PK`), for an action $a \colon G \times_B X \to X$ of $G$ on an algebraic space $X$ over $B$, the quotient stack $[X/G]$ is an algebraic stack if and only if there exists a morphism of algebraic spaces $\varphi \colon X' \to X$ such that the map $G \times_B X' \to X$, $(g, x') \mapsto a(g, \varphi(x'))$, is a surjection of fppf sheaves and both projections from the algebraic space

$$X''(T) = \bigl\{(x'_1, g, x'_2) \in (X' \times_B G \times_B X')(T) \;\big|\; \varphi(x'_1) = a(g, \varphi(x'_2))\bigr\}$$

to $X'$ are flat and locally of finite presentation. For $X = B$ with trivial action, sufficiency follows from Artin's representability theorem for fppf groupoids, while necessity descends flatness and local finite presentation of $G \to B$ from the resulting surjection $B' \to B$.

## Depends on

- [Classifying stack of a group algebraic space and fppf torsors](../fibered-categories-and-stacks/classifying-stack-of-a-group-algebraic-space.md)
- [Artin's representability theorem for fppf groupoids](artin-representability-of-fppf-groupoids.md)
- [Is Artin Stack](../fppf-stacks-atlases-and-small-sites/general-stack-geometry/is-artin-stack.md)

## Proof depends on

- [Classifying stack of a group algebraic space and fppf torsors](../fibered-categories-and-stacks/classifying-stack-of-a-group-algebraic-space.md)
- [Artin's representability theorem for fppf groupoids](artin-representability-of-fppf-groupoids.md)
- [Quotient stack of a smooth groupoid or smooth group scheme is algebraic](quotient-stack-of-a-smooth-groupoid-is-algebraic.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Lemma ([Tag 06PL](https://stacks.math.columbia.edu/tag/06PL)) and Lemma ([Tag 06PK](https://stacks.math.columbia.edu/tag/06PK)).
