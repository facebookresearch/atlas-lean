# Extinction of founder lines and loss of a set of types

Consider a [neutral clonal Galton–Watson population](neutral-clonal-type-counts.md)
with $N\ge 1$ founders of fixed types $t_1,\ldots,t_N$ in a set $T$. Offspring
numbers are independent with common law $\nu$ on $\mathbb N$, and children
inherit their parent's type. Let $q$ be the [extinction probability](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
of a single founder's line.

The $N$ descendant trees are mutually independent. Let $D_i$ be the event
that founder $i$ has no descendants in some generation. For a fixed set
$S\subseteq T$, write $I_S=\{i:t_i\in S\}$ and suppose $j=|I_S|>0$.
The event that all designated types disappear has probability

$$\mathbb P(\tau(S)<\infty)
=\mathbb P\Big(\bigcap_{i\in I_S}D_i\Big)=q^j.$$

Here $\tau(S)$ is the first generation with no individual of any type in
$S$. The exponent counts founders, not distinct types. Loss of these labels
alone does not specify a loss of adaptive potential without a functional or
environmental interpretation of the types.

## Depends on

- [Neutral clonal type counts and loss times](neutral-clonal-type-counts.md)
- [Galton–Watson extinction probability](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)
- [Independence of random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Independence of disjoint blocks of σ-algebras](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-bi-sup-of-pairwise-disjoint.md)
- [Projection of labelled trees to generation counts](../../../Probability/branching-processes/galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Convergence of extinction probabilities by generation](../../../Probability/branching-processes/galton-watson-process/tendsto-law-real-zero.md)
- [Continuity from below](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md)

## Expansion

Separate the independence statement for whole trees from the loss event
for a finite group of founders, including groups with repeated types.

## Sources

The founder-line and type-loss formulas are derived here for the neutral
clonal model.
