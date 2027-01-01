# Loss probability for a fixed set of clonal founder types

In a neutral clonal Galton–Watson population, let $N\ge1$ founders have fixed types $t_1,\ldots,t_N$ in a set $T$. Offspring counts are independent with common probability law $\nu$ on $\{0,1,\ldots\}$, and each child inherits its parent's type. Let $q$ be the extinction probability of a single founder's line.

Write $X_{i,n}$ for the size of generation $n$ in founder $i$'s tree, with $X_{i,0}=1$. Let $D_i$ be the event that $X_{i,n}=0$ for some $n$. Fix $S\subseteq T$, set $I_S=\{i:t_i\in S\}$, and assume $j=|I_S|>0$. Let $\tau(S)$ be the first generation with no individual of any type in $S$, or $\infty$ if there is no such generation. Then

$$
\{\tau(S) < \infty\}=\bigcap_{i\in I_S}D_i,
\qquad
\mathbb P(\tau(S) < \infty)=q^j.
$$

The exponent counts founders, not distinct types. The formula includes $q=0$ and $q=1$. When $j=N$ the event is population extinction. Loss of these labels alone does not establish a loss of adaptive potential.

## Depends on

- [Type counts and loss times in a neutral clonal Galton–Watson population](neutral-clonal-type-counts.md): the number of individuals of types in $S$ at generation $n$ is $\sum_{i\in I_S}X_{i,n}$.
- [Extinction probability of a Galton–Watson process](../../../Probability/branching-processes/galton-watson-process/extinction-prob.md)

## Proof depends on

- [Labelled Galton–Watson trees and projection to generation counts](../../../Probability/branching-processes/galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md): each $X_{i,n}$ has the generation law for one founder. Empty generations remain empty, so the last of finitely many line extinctions gives a common empty generation for the designated lines.
- [Continuity from below](../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/tendsto-measure-i-union-at-top.md): the events $\{X_{i,n}=0\}$ increase to $D_i$.
- [Extinction by generation n converges to the extinction probability](../../../Probability/branching-processes/galton-watson-process/tendsto-law-real-zero.md): the probabilities of those events tend to $q$.
- [Independence of descendant trees grouped by founder](independence-of-descendant-trees-grouped-by-founder.md): each $D_i$ depends only on founder $i$'s tree, so the probability of the intersection is the product of the line extinction probabilities.

## Sources

The founder-line and type-loss formulas are derived here for the neutral clonal model.
