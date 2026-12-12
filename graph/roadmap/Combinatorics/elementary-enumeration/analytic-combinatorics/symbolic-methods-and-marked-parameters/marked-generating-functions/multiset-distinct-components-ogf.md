# Counting multisets by the number of distinct components

Let $B$ be an unlabelled combinatorial class whose objects all have positive size. Write $b_j$ for the number of objects in $B$ of size $j$. For a finite multiset $M$ over $B$, let $s(M)$ be its total size, counting repetitions, and let $d(M)$ count the different objects of $B$ present in $M$. Two different objects of the same size count separately in $d(M)$; several copies of one object count only once.

The ordinary generating function of these multisets, including the empty multiset, is

$$
\sum_{M\in\operatorname{MSET}(B)} z^{s(M)}u^{d(M)}
=\prod_{j\ge 1}\left(1+\frac{u z^j}{1-z^j}\right)^{b_j}.
$$

The product is formal in $\mathbb Q[u][[z]]$: for each $N\ge 0$, only factors with $j\le N$ are needed through degree $N$ in $z$.

## Depends on

- [Combinatorial class](../ordinary-symbolic-method/combinatorial-class.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)
- [Multiset construction for unlabelled classes](../ordinary-symbolic-method/multiset-construction.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)

## Proof depends on

- [Ordinary marked series of sequences](marked-sequences.md)
- [Ordinary marked series of a disjoint sum](marked-disjoint-sum.md)
- [Ordinary marked series of a Cartesian product](marked-cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009. [§III.3.3, Note III.9, p. 171](https://ac.cs.princeton.edu/home/AC.pdf) gives the distinct-component statistic and its product. [§I.2.1, multiset construction, p. 26; Theorem I.1, pp. 27–30, especially (24); and Appendix A.5, p. 731](https://ac.cs.princeton.edu/home/AC.pdf) specify the size convention, positive-size domain and formal product interpretation.
