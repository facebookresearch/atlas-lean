# Counting series of multisets with a fixed number of members

Let $(X,w)$ be a combinatorial class with no objects of size zero and with counting series $F(t)=\sum_{n\ge1}|X_n|\,t^n$. For an integer $k\ge0$, let $\operatorname{MSET}_k(X)$ be the class of those multisets of the multiset construction on $X$ that have exactly $k$ members counted with multiplicity, that is, lists of length $k$ over $X$ up to permutation of the positions, with the size added over all members with multiplicity. Work in $R[[t]]$ with $R=\mathbb Q[v]$, and put

$$L(t,v)=\sum_{r\ge1}\frac{v^r}{r}\,F(t^r).$$

Only the terms with $r\le n$ contribute to $[t^n]L$, a polynomial in $v$, and $L$ has zero constant term, so its formal exponential is defined in $R[[t]]$. Taking in every coefficient of $\exp L$ the coefficient of $v^k$ gives the counting series of $\operatorname{MSET}_k(X)$:

$$\sum_{n\ge0}|\operatorname{MSET}_k(X)_n|\,t^n=[v^k]\exp\Big(\sum_{r\ge1}\frac{v^r}{r}\,F(t^r)\Big).$$

## Depends on

- [Multiset construction for unlabelled classes](../ordinary-symbolic-method/multiset-construction.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Exp–log form of the marked multiset product](../marked-generating-functions/marked-multisets-exp-log.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)
- [Inheritance of a parameter under unlabelled constructions](../marked-generating-functions/inherited-parameter.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.6.1, Theorem I.3 (multiset case), p. 84, and its proof, pp. 84–85](https://ac.cs.princeton.edu/home/AC.pdf).
