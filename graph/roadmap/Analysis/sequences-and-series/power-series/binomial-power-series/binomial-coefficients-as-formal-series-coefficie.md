# Binomial coefficients as formal series coefficients

Let $R$ be a commutative binomial ring, $r\in R$, and $A$ a type with a distinguished element $1$ and a scalar action of $R$. The binomial series with exponent $r$ has coefficient $\binom{r}{n}\mathbin{\cdot}1$ in degree $n$ for each natural number $n$. Here $\binom{r}{n}$ is the unique $b\in R$ satisfying $n!\,b=\prod_{j=0}^{n-1}(r-j)$ in $R$, with empty product $1$; $n!$ need not be invertible. The dot denotes the action of this element of $R$ on $1\in A$.

## Sources

Source: Mathlib, [`PowerSeries.binomialSeries`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/Binomial.lean#L46 "PowerSeries.binomialSeries").
