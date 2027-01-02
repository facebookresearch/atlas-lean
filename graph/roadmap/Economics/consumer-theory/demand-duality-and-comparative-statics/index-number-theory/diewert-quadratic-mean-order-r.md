# Quadratic mean of order r index exactness

For each nonzero order $r$, the quadratic mean of order $r$ quantity index is exact for the quadratic mean of order $r$ aggregator. Since that aggregator is a flexible functional form, every such index is superlative, and $r=2$ recovers the Fisher ideal index.

**Setting.** Fix $r\ne 0$ and a symmetric matrix $A=(a_{nm})$. Let $C\subseteq\mathbb{R}^N_{++}$ be an open cone on which $\sum_{n,m}a_{nm}q_n^{r/2}q_m^{r/2}>0$, and define $f_r:C\to\mathbb{R}_{++}$ by

$$
f_r(q)=\Big(\sum_{n,m}a_{nm}q_n^{r/2}q_m^{r/2}\Big)^{1/r}.
$$

For $t\in\{0,1\}$ let $p^t\in\mathbb{R}^N_{++}$ and let $q^t\in C$ maximize $f_r$ over $\{q\in C: p^t\cdot q\le p^t\cdot q^t\}$, with shares $s_n^t$.

**Theorem (Diewert 1976).** 

$$
\frac{f_r(q^1)}{f_r(q^0)}=Q_r:=\Big(\sum_n s_n^0\Big(\frac{q_n^1}{q_n^0}\Big)^{r/2}\Big)^{1/r}\Big(\sum_n s_n^1\Big(\frac{q_n^1}{q_n^0}\Big)^{-r/2}\Big)^{-1/r}.
$$

The family $f_r$ is flexible, each member being considered on an open cone $C$ around the point where it matches the given function, so $Q_r$ is superlative; for $r=2$, $Q_2=Q_F$.

**Proof idea.** Optimality and Euler's identity give $s_n^t=\sum_m a_{nm}(q_n^t)^{r/2}(q_m^t)^{r/2}/f_r(q^t)^r$. Hence both bracketed sums equal the positive cross term $\sum_{n,m}a_{nm}(q_n^1)^{r/2}(q_m^0)^{r/2}$ divided by $f_r(q^0)^r$ and $f_r(q^1)^r$ respectively, and the ratio is $(f_r(q^1)/f_r(q^0))^r$.

## Depends on

- [Economic price and quantity indexes](economic-price-quantity-index.md)
- [Bilateral index number formulas](bilateral-index-formulas.md)

## Proof depends on

None.

## Sources

- [Diewert (1976), Exact and superlative index numbers, Journal of Econometrics 4, 115–145](https://doi.org/10.1016/0304-4076(76)90009-9)
