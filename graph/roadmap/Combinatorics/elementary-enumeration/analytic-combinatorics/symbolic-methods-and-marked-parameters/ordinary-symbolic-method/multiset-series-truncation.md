# The multiset series up to a given degree depends only on the objects of at most that size

Let $(X,w)$ be a combinatorial class with no object of size zero, with counts $c_j=|X_j|$ and $F(t)=\sum_{j\ge1}c_jt^j$, and let $m\ge1$. Let $X^{(\le m)}$ be the class of the objects of $X$ of size at most $m$, with the restricted size function, and $F^{(\le m)}(t)=\sum_{j=1}^mc_jt^j$.

1. Write $\sum_{n\ge0}|\mathrm{MSET}(X)_n|\,t^n$ for the counting series of the multiset class of $X$, and likewise for $X^{(\le m)}$. For every $n\le m$, the layer of size $n$ of the multiset class of $X$ consists of the multisets whose members all lie in $X^{(\le m)}$, since every member has size at least $1$ and at most $n$. So it is the layer of size $n$ of the multiset class of $X^{(\le m)}$, and the two counting series agree up to degree $m$.
2. For every $n\le m$, the coefficients of $t^n$ in $\prod_{j\ge1}(1-t^j)^{-c_j}$ and in $\exp\bigl(\sum_{r\ge1}F(t^r)/r\bigr)$ are those of $\prod_{j=1}^m(1-t^j)^{-c_j}$ and of $\exp\bigl(\sum_{r\ge1}F^{(\le m)}(t^r)/r\bigr)$. The infinite product and the infinite sum are read coefficient by coefficient: the factor $(1-t^j)^{-c_j}$ is $1$ up to degree $j-1$, and $F(t^r)$ has no term of degree below $r$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Multiset construction for unlabelled classes](multiset-construction.md)

## Proof depends on

- [Coefficient of the exponential in a given degree](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/coeff-exp-of-constant-coeff-zero-degree.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009 (read in the authors' PDF dated 2008-10-03): [Theorem I.1, proof, "Powerset construction", p. 29 (each $A_n$ depends only on those $B_j$ with $j\le n$; the truncations $B^{(\le m)}$ and the remainder $O(z^{m+1})$), used for the multiset case by "The case of an infinite class $B$ follows by a limit argument analogous [to] the one used for powersets" (the bracketed word is missing in the source), p. 30](https://ac.cs.princeton.edu/home/AC.pdf); [Appendix A.5, p. 730 (formal convergence of sums and products)](https://ac.cs.princeton.edu/home/AC.pdf).
