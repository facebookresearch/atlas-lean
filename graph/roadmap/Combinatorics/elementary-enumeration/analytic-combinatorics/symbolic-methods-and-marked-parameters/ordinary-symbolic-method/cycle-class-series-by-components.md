# Bivariate series of the cycles over a class

Let $(A,w)$ be a combinatorial class with no object of size zero and counting series $A(z)=\sum_{n\ge1}|A_n|z^n$. A sequence over $A$ is a finite nonempty list $\sigma=(x_1,\dots,x_\ell)$ of objects of $A$, with length $\ell(\sigma)=\ell$ and size $|\sigma|=\sum_iw(x_i)$; $S$ is the class of sequences over $A$ and $PS\subseteq S$ the class of primitive sequences, those that are not a repetition $\tau^k$ of a shorter sequence $\tau$ with $k\ge2$. A cycle over $A$ is a sequence taken up to rotation; its length and size are those of any representative, and $C$ is the class of cycles over $A$. For a class $X$ of such objects, $X(z,u)=\sum_{x\in X}z^{|x|}u^{\ell(x)}$ is its bivariate series, in $\mathbb Q[u][[z]]$ because an object of size $n$ has length at most $n$.

The bivariate series of the cycles over $A$ is

$$C(z,u)=\sum_{k\ge1}\frac{\varphi(k)}{k}\log\frac{1}{1-u^kA(z^k)},$$

where $\varphi$ is Euler's totient function and the logarithm is expanded formally at a series with constant coefficient one. Setting $u=1$ gives the counting series of the cycle construction.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Cycle construction for unlabelled classes](cycle-construction.md)
- [Ordinary generating function of a marked class](../marked-generating-functions/ordinary-marked-series.md)
- [Euler’s totient function](../../../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Bivariate series of the primitive cycles over a class](primitive-cycle-series.md)
- [Totient-weighted divisor sum identity](../../../necklaces-over-a-group-with-identity-product/sum-div-mul-eq-sum-totient-mul.md), for $\sum_{d\mid k}\mu(d)/d=\varphi(k)/k$

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Appendix A.4, pp. 729–730, last two displays and Eq. (10) (every cycle is a repetition of a unique primitive cycle, $C(z,u)=\sum_k PC(z^k,u^k)$, and the arithmetical identity $\sum_{d\mid k}\mu(d)/d=\varphi(k)/k$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
