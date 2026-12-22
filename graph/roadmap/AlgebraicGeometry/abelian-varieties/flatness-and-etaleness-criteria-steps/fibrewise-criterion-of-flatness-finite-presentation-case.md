# Fibrewise criterion of flatness for local rings, finite presentation case

This node is still to be broken down: the statement is precise, but its proof is not.

Let $R \to S \to S'$ be local homomorphisms of local rings, $\mathfrak m$ the maximal ideal of $R$
and $M$ an $S'$-module. Assume that $R \to S'$ is essentially of finite presentation, that
$R \to S$ is essentially of finite type, that $M$ is a nonzero $S'$-module of finite presentation,
that $M / \mathfrak m M$ is flat over $S / \mathfrak m S$ and that $M$ is flat over $R$. Then $S$
is essentially of finite presentation and flat over $R$, and $M$ is flat over $S$.

## Proof depends on

- [Fibrewise criterion of flatness, Noetherian case](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md),
  for the case reached by Noetherian approximation

Its other inputs are listed under Expansion.

## Expansion

A good expansion has pages for: the case where $S$ is essentially of finite presentation over $R$
(Stacks project, Algebra, Lemma 10.128.8), by absolute Noetherian approximation of the data
(Section 10.127), Lemma 10.128.3 (Tag 00R6), which passes the flatness of a module to a stage of
the approximation, and the [Noetherian case](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-and-flat-of-flat-of-flat-quotient-m.md);
and Lemma 10.128.4 (Tag 046Y), which shows that $S$ is essentially of finite presentation over $R$,
as in the proof of the Stacks project, Algebra, Lemma 10.128.9.

## Sources

- The Stacks project, <https://stacks.math.columbia.edu>, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  Algebra, Lemma 10.128.9 (Tag 05UV), critère de platitude par fibres.
