# Fibrewise criterion of flatness for Noetherian local rings

Let $R \to S \to S'$ be local homomorphisms of Noetherian local rings, $\mathfrak m$ the maximal
ideal of $R$ and $M$ a nonzero finite $S'$-module. If $M / \mathfrak m M$ is flat over
$S / \mathfrak m S$ and $M$ is flat over $R$, then $S$ is flat over $R$ and $M$ is flat over $S$.

The proof applies the variant of the
[local criterion for flatness](../../../RingTheory/not-yet-classified/flat-of-comap-maximal-ideal-r-tensor-inj.md)
for an ideal (the Stacks project, Algebra, Lemma 10.99.10, Tag 00ML) to $M$ over $S$: with
$I = \mathfrak m S$, $M / IM$ is flat over $S / I$, and the flatness of $M$ over $R$ gives the
vanishing of $\operatorname{Tor}_1^S(S/I, M)$. The variant follows from the local criterion, as
that vanishing gives the vanishing of $\operatorname{Tor}_1^S(\kappa, M)$ for the residue field
$\kappa$ of $S$ (Lemma 10.99.8).

## Proof depends on

- [Local criterion for flatness](../../../RingTheory/not-yet-classified/flat-of-comap-maximal-ideal-r-tensor-inj.md)

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>: Algebra, Lemma 10.99.15 (Tag 00MP),
  critère de platitude par fibres, Noetherian case.
