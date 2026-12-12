# Ordinary generating function of a multiset class

Let $F(t)=\sum_{j\ge0}c_jt^j$ be the ordinary generating function of the counts in a class $X$, and assume that $X$ has no size-zero objects. The multiset construction on such classes is admissible and has ordinary generating function

$$\prod_{j\ge1}(1-t^j)^{-c_j}=\exp\!\left(\sum_{r\ge1}\frac{F(t^r)}{r}\right).$$

These are formal operations in $\mathbb Q[[t]]$, with the infinite product and sum interpreted coefficient by coefficient.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Multiset construction for unlabelled classes](multiset-construction.md)

## Proof depends on

- [Euler product for the counting series of the multiset class of a finite class](finite-multiset-euler-product.md)
- [Exponential form of a finite Euler product](euler-product-exp-form.md)
- [The multiset series up to a given degree depends only on the objects of at most that size](multiset-series-truncation.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009 (read in the authors' full text, typeset 3 October 2008), [Theorem I.1, pp. 27–30 (multiset rule)](https://ac.cs.princeton.edu/home/AC.pdf).
