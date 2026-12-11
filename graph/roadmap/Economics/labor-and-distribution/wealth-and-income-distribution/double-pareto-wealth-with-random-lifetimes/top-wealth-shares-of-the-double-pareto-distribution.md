
# The top 1% wealth share of the double Pareto distribution

Let wealth have [the double Pareto stationary density](stationary-wealth-is-double-pareto.md) with $\varphi_2 < -1$, and let $p = 0.99$, and suppose $p$ exceeds the mass $\bar c/\varphi_1$ below $w_0$. Then the $99$th percentile of wealth is

$$\hat w_p = w_0 \Bigl[ 1 + \varphi_2 \Bigl( \frac{p}{\bar c} - \frac{1}{\varphi_1} \Bigr) \Bigr]^{1/\varphi_2} > w_0,$$

and the share of total wealth held by the top $1\%$ is

$$S_p = \frac{c_2\, \hat w_p^{\,1 + \varphi_2}/(1 + \varphi_2)}{c_2\, w_0^{1 + \varphi_2}/(1 + \varphi_2) - c_1\, w_0^{1 + \varphi_1}/(1 + \varphi_1)}.$$

The top 1% share is the case $p = 0.99$.

## Depends on

- [Stationary wealth is double Pareto](stationary-wealth-is-double-pareto.md)

## Proof depends on

The proof is integration of power functions; it cites no outside theorem.

*Quantile.* In log wealth, the mass below $x_0$ is $\bar c/\varphi_1 < p$, so the quantile lies above $w_0$. For $\hat x > x_0$ the mass below $\hat x$ is

$$\frac{\bar c}{\varphi_1} + \frac{\bar c\, \bigl(e^{\varphi_2 (\hat x - x_0)} - 1\bigr)}{\varphi_2}.$$

Setting it equal to $p$ gives $e^{\varphi_2 (\hat x - x_0)} = 1 + \varphi_2 (p/\bar c - 1/\varphi_1)$. The right side lies in $(0, 1)$, because $p/\bar c - 1/\varphi_1$ lies strictly between $0$ and $-1/\varphi_2$ (the total mass is $\bar c (1/\varphi_1 - 1/\varphi_2) = 1$). Taking logarithms gives $\hat w_p = e^{\hat x}$.

*Share.* Wealth above $\hat w_p$ is

$$\int_{\hat w_p}^\infty c_2 w^{\varphi_2}\, dw = -\frac{c_2\, \hat w_p^{\,1 + \varphi_2}}{1 + \varphi_2},$$

and total wealth is

$$\int_0^{w_0} c_1 w^{\varphi_1}\, dw + \int_{w_0}^\infty c_2 w^{\varphi_2}\, dw = \frac{c_1 w_0^{1 + \varphi_1}}{1 + \varphi_1} - \frac{c_2 w_0^{1 + \varphi_2}}{1 + \varphi_2}.$$

Their ratio, with numerator and denominator multiplied by $-1$, is $S_p$.

## Sources
- K. Kasa and X. Lei, "Risk, uncertainty, and the dynamics of inequality", *Journal of Monetary Economics* 94:60–78, 2018, <https://doi.org/10.1016/j.jmoneco.2017.11.008> (version read: the typeset journal article): Section 4.1, Lemma 4.6 with (4.22), which states the top 1% share with the 99th percentile $\hat w$ and $\bar c = \varphi_1 \varphi_2 / (\varphi_2 - \varphi_1)$. This page writes the condition $p > \bar c/\varphi_1$, under which the percentile lies in the upper branch.
