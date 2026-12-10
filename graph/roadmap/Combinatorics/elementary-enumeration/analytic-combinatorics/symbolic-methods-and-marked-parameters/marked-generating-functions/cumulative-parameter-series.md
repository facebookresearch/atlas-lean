# Generating function for total values of a parameter

Let $H\in\mathbb Q[u][[t]]$ be the ordinary or exponential marked series of a combinatorial class $(X,w)$ with scalar parameter $\xi:X\to\mathbb N$. Write $P_n=[t^n]H$ and let $\omega_n$ be $1$ for the ordinary series and $n!$ for the exponential series. Differentiate each coefficient polynomial in $u$ and then evaluate at $1$. The resulting series satisfies

$$[t^n](\partial_u H)(t,1)=P_n'(1)=\frac{1}{\omega_n}\sum_{x\in X_n}\xi(x)\qquad(n\in\mathbb N).$$

## Depends on

- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Exponential generating function of a marked class](exponential-marked-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.2.1, formula for the first accumulated moment and Note III.2, p. 159](https://ac.cs.princeton.edu/home/AC.pdf).
