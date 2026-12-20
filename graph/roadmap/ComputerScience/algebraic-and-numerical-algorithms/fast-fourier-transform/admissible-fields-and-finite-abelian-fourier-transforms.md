# Admissible fields and the Fourier transforms of a finite abelian group

Let $G$ be a finite abelian group, written additively, of order $n$, and $K$ a field. Write $\widehat G$ for the set of group homomorphisms $G\to K^\times$.

**Definition.** The field $K$ is *admissible* for $G$ if $n\ne0$ in $K$ and $K$ contains a primitive root of unity whose order is the exponent of $G$. The *forward transform* of $G$ over $K$ is the matrix with rows indexed by $\widehat G$, columns by $G$, and entry $\chi(g)$ in row $\chi$ and column $g$. The *normalized inverse transform* has rows indexed by $G$, columns by $\widehat G$, and entry $n^{-1}\chi(-g)$ in row $g$ and column $\chi$.

## Depends on

None.

## Proof depends on

None.

## Sources

- OpenAI, [characters, the forward transform, admissible fields and the normalized inverse transform](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L202-L224), among the definitions of the [pinned statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/ExactFourier.lean#L294-L311) of `batchedFourierComplexity`.
