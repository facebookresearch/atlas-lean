# Type counts and loss times in a neutral clonal Galton–Watson population

Start generation $0$ with $N\ge 1$ haploid founders, where $N$ is an integer.
Founder $i\in\{1,\ldots,N\}$ has a fixed type $t_i$ in a set $T$. Each
individual independently produces a number of children with the same
probability law $\nu$ on $\mathbb N=\{0,1,\ldots\}$, irrespective of type.
Every child inherits its parent's type. There is no mutation, mating or
selection.

Write $X_{i,n}$ for the size of generation $n$ in the
[Galton–Watson tree](../../../Probability/branching-processes/galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
rooted at founder $i$, with $X_{i,0}=1$. For a fixed set $S\subseteq T$ of
designated types, define their combined count and their loss time by

$$Z_n(S)=\sum_{i:\,t_i\in S}X_{i,n},\qquad
\tau(S)=\inf\{n\in\mathbb N:Z_n(S)=0\}.$$

An empty sum is zero and $\inf\varnothing=\infty$. The population extinction
time is $\tau(T)$.

## Depends on

- [Labelled Galton–Watson trees and generation counts](../../../Probability/branching-processes/galton-watson-process/ulam-harris-labelled-galton-watson-trees-and-pro.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

None.

## Sources

The neutral clonal model and the loss-time convention are defined here.
