# Ordinary generating function of a finite-subset class

Let $c_j$ count the size-$j$ objects of $X$, and let $F(t)=\sum_{j\ge0}c_jt^j$. Assume $X$ has no size-zero objects. The finite-subset construction on such classes is admissible and has ordinary generating function

$$\prod_{j\ge1}(1+t^j)^{c_j}=\exp\!\left(\sum_{r\ge1}\frac{(-1)^{r-1}}{r}F(t^r)\right).$$

The product and sum are taken coefficient by coefficient; the exponential is formal over $\mathbb Q$.

## Expansion

A good expansion breaks this rule into the steps of the source's proof (Theorem I.1, proof, pp. 28–29), each on its own page.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Finite-subset construction for unlabelled classes](powerset-construction.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, pp. 27–29 (powerset rule)](https://ac.cs.princeton.edu/home/AC.pdf).
