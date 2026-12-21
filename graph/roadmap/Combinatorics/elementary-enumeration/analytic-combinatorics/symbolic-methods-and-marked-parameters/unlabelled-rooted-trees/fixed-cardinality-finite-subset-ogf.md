# Counting series of finite subsets with a fixed number of members

Let $(X,w)$ be a combinatorial class with no objects of size zero and with counting series $F(t)=\sum_{n\ge1}|X_n|\,t^n$. For an integer $k\ge0$, let $\operatorname{PSET}_k(X)$ be the class of the $k$-element subsets of $X$, with the size of a subset the sum of the sizes of its members. Working in $R[[t]]$ with $R=\mathbb Q[v]$, the series $\sum_{r\ge1}(-1)^{r-1}v^rF(t^r)/r$ has zero constant term, and taking the coefficient of $v^k$ in every coefficient of its formal exponential gives the counting series of $\operatorname{PSET}_k(X)$:

$$\sum_{n\ge0}|\operatorname{PSET}_k(X)_n|\,t^n=[v^k]\exp\Big(\sum_{r\ge1}\frac{(-1)^{r-1}v^r}{r}\,F(t^r)\Big).$$

The right-hand side is a polynomial in the series $F(t),F(t^2),\ldots,F(t^k)$.

## Depends on

- [Finite-subset construction for unlabelled classes](../ordinary-symbolic-method/powerset-construction.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Ordinary marked series of finite subsets](../marked-generating-functions/marked-finite-subsets.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)
- [Inheritance of a parameter under unlabelled constructions](../marked-generating-functions/inherited-parameter.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.6.1, Theorem I.3 (finite-subset case), p. 84, and its proof, pp. 84–85](https://ac.cs.princeton.edu/home/AC.pdf).
