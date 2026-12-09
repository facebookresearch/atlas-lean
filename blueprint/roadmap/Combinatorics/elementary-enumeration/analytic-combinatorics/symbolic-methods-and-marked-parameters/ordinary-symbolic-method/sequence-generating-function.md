# Ordinary generating function of a sequence class

Let $X$ be a combinatorial class without size-zero objects. Write $F(t)=\sum_{n\ge0}|X_n|t^n$ for its counting series, interpreting the counts in $\mathbb Z[[t]]$. The sequence construction on such classes is admissible, and the class of finite lists over $X$ has counting series $(1-F(t))^{-1}$, with the inverse taken in formal power series.

## Expansion

For each fixed length, apply the weighted-product counting identity to write the series as a power of $F$. Sum over lengths using the formal geometric identity for a series of zero constant term. At each degree only finitely many lengths contribute, because the components all have positive size.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Sequence construction for unlabelled classes](sequence-construction.md)

## Proof depends on

- [Cartesian product of combinatorial classes](cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, pp. 27–28 (sequence rule)](https://ac.cs.princeton.edu/home/AC.pdf).
