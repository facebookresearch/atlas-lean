# Subexponential distribution

A distribution on the half-line is subexponential when the tail of the sum of two independent copies is asymptotically twice the tail of one copy; this is the standard class of heavy-tailed claim laws in ruin theory.

**Setting.** Let $F$ be a distribution function on $[0,\infty)$ with $\overline{F}(x)=1-F(x)>0$ for every $x\ge 0$, and let $F^{*n}$ denote its $n$-fold convolution.

**Definition (subexponential class).** $F$ is subexponential, written $F\in\mathcal{S}$, if

$$
\lim_{x\to\infty}\frac{\overline{F^{*2}}(x)}{\overline{F}(x)}=2.
$$

**Standard consequences.** For every $F$ on $[0,\infty)$ with everywhere positive tail one has $\liminf_{x\to\infty}\overline{F^{*2}}(x)/\overline{F}(x)\ge 2$. If $F\in\mathcal{S}$, then $\overline{F^{*n}}(x)\sim n\overline{F}(x)$ for every $n\ge 2$; $F$ is long-tailed, that is $\overline{F}(x+y)/\overline{F}(x)\to 1$ for each fixed $y$; and $e^{\varepsilon x}\overline{F}(x)\to\infty$ for every $\varepsilon>0$. Pareto, lognormal and Weibull laws with shape parameter in $(0,1)$ are subexponential.

## Depends on

None.

## Proof depends on

None.

## Sources

- [S. Asmussen, H. Albrecher, Ruin Probabilities, 2nd ed., World Scientific (2010)](https://doi.org/10.1142/7431)
- Related ruin application: [P. Embrechts, N. Veraverbeke, Estimates for the probability of ruin with special emphasis on the possibility of large claims, Insurance: Mathematics and Economics 1 (1982) 55–72](https://doi.org/10.1016/0167-6687(82)90021-x)
