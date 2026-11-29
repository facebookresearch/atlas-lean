# Fibrewise criterion of flatness for Noetherian local rings

Let $R \to S \to S'$ be local homomorphisms of Noetherian local rings, $\mathfrak m$ the maximal
ideal of $R$ and $M$ a nonzero finite $S'$-module. If $M / \mathfrak m M$ is flat over
$S / \mathfrak m S$ and $M$ is flat over $R$, then $S$ is flat over $R$ and $M$ is flat over $S$.

The proof applies the [local criterion for flatness](local-criterion-for-flatness.md) to $M$ over
$S$: with $I = \mathfrak m S$, $M / IM$ is flat over $S / I$, and the flatness of $M$ over $R$
gives the vanishing of $\operatorname{Tor}_1^S(S/I, M)$.

## Proof depends on

- [Local criterion for flatness](local-criterion-for-flatness.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>: Algebra, Lemma 10.99.15 (Tag 00MP),
  critère de platitude par fibres, Noetherian case.
