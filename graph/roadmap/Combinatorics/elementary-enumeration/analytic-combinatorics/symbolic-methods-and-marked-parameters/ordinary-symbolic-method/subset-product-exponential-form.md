# Exponential form of the finite-subset product

Let $(c_n)_{n\ge1}$ be a sequence of natural numbers with $c_n=0$ for all but finitely many $n$, and let $F(t)=\sum_{n\ge1}c_nt^n$. In the ring $\mathbb Q[[t]]$ of formal power series,

$$\prod_{n\ge1}(1+t^n)^{c_n}=\exp\!\left(\sum_{k\ge1}\frac{(-1)^{k-1}}{k}F(t^k)\right).$$

Here $\exp(w)=\sum_{m\ge0}w^m/m!$ is the formal exponential of a series $w$ with constant coefficient zero, and the series in the exponent has constant coefficient zero because $c_0=0$. The product has finitely many factors different from $1$.

## Depends on

- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof, "Powerset construction", p. 29, equation (23) (the exponential–logarithm transformation $A(z)=\exp(\log A(z))$, the expansion $\log(1+u)=u-u^2/2+u^3/3-\cdots$ and the exchange of the order of summation)](https://ac.cs.princeton.edu/home/AC.pdf).
