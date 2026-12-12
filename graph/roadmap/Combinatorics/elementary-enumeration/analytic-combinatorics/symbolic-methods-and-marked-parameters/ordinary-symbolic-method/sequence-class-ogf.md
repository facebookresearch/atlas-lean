# Ordinary generating function of a sequence class

Let $X$ be a combinatorial class without size-zero objects. Write $F(t)=\sum_{n\ge0}|X_n|t^n$ for its counting series, interpreting the counts in $\mathbb Z[[t]]$. The sequence construction on such classes is admissible, and the class of finite lists over $X$ has counting series $(1-F(t))^{-1}$, with the inverse taken in formal power series. Here $1-F(t)$ is a unit of $\mathbb Z[[t]]$, since its constant coefficient is $1$.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Sequence construction for unlabelled classes](sequence-construction.md)

## Proof depends on

- [Counting series of a sequence class by length](sequence-series-by-length.md)
- [Formal geometric series with zero constant coefficient](../../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, pp. 27–28 (sequence rule and its proof)](https://ac.cs.princeton.edu/home/AC.pdf).
