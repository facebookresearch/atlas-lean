# Counting series of cycles with a fixed number of components

Let $(X,w)$ be a combinatorial class with no objects of size zero and with counting series $F(t)=\sum_{n\ge1}|X_n|\,t^n$. For an integer $k\ge1$, let $\operatorname{CYC}_k(X)$ be the class of cycles of the cycle construction on $X$ formed from lists of length exactly $k$, that is, lists of $k$ objects of $X$ up to cyclic rotation, with the size the sum of the sizes of the entries. Working in $R[[t]]$ with $R=\mathbb Q[v]$ and with $\varphi$ Euler's totient function,

$$\sum_{n\ge0}|\operatorname{CYC}_k(X)_n|\,t^n=[v^k]\sum_{l\ge1}\frac{\varphi(l)}{l}\log\frac1{1-v^lF(t^l)},$$

where $\log\frac1{1-Z}=\sum_{j\ge1}Z^j/j$ for $Z$ with zero constant term and the coefficient of $v^k$ is taken in every coefficient of the series in $t$.

## Depends on

- [Cycle construction for unlabelled classes](../ordinary-symbolic-method/cycle-construction.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)
- [Euler's totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-s-totient-function/euler-totient.md)

## Proof depends on

- [Ordinary marked series of cycles](../marked-generating-functions/marked-cycle-series.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)
- [Inheritance of a parameter under unlabelled constructions](../marked-generating-functions/inherited-parameter.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.6.1, Theorem I.3 (cycle case), p. 84, and its proof, p. 85, using the bivariate cycle series of Appendix A.4, pp. 729–730](https://ac.cs.princeton.edu/home/AC.pdf).
