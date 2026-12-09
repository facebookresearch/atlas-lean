# Ordinary generating function of a multiset class

Let $F(t)=\sum_{j\ge0}c_jt^j$ be the ordinary generating function of the counts in a class $X$, and assume that $X$ has no size-zero objects. The multiset construction on such classes is admissible and has ordinary generating function

$$\prod_{j\ge1}(1-t^j)^{-c_j}=\exp\!\left(\sum_{r\ge1}\frac{F(t^r)}{r}\right).$$

These are formal operations in $\mathbb Q[[t]]$, with the infinite product and sum interpreted coefficient by coefficient.

## Expansion

For a finite input class, assign a nonnegative multiplicity to each object, use the formal geometric series for that multiplicity, and regroup the factors by size. Extend coefficient by coefficient to general inputs, then apply the formal logarithm and exponential identities.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Multiset construction for unlabelled classes](multiset-construction.md)

## Proof depends on

- [Ordinary generating function of a sequence class](sequence-generating-function.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, pp. 27–30 (multiset rule)](https://ac.cs.princeton.edu/home/AC.pdf).
