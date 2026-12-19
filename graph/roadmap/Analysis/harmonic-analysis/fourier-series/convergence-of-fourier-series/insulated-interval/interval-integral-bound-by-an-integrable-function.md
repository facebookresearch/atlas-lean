# Bounding an interval integral by an integrable function

Let $a\le b$ be real and $\mu$ a measure on the Borel sets of $\mathbb R$. Let $E$ be a real normed vector space, $f:\mathbb R\to E$ and $g:\mathbb R\to\mathbb R$. Suppose $g$ is interval integrable from $a$ to $b$ with respect to $\mu$ and $\|f(t)\|\le g(t)$ for $\mu$-almost every $t\in(a,b]$. Then

$$
\left\|\int_a^b f(t)\,d\mu(t)\right\|\le\int_a^b g(t)\,d\mu(t).
$$

There is no separate integrability hypothesis on $f$. The Bochner integral convention gives zero for a nonintegrable integrand.

## Sources

- Mathlib, [`intervalIntegral.norm_integral_le_of_norm_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L763-L767).
