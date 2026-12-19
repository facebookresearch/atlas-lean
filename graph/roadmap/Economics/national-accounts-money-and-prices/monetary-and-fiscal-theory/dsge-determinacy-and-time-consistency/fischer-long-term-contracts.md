# Fischer long-term contracts and policy effectiveness

With rational expectations and two-period nominal wage contracts, money can respond to shocks that occur after the older contracts were signed, so a systematic feedback rule changes the variance of output and policy ineffectiveness fails.

**Setting.** Half the labor force signs at $t-1$ and half at $t-2$ for period $t$, each setting the wage equal to the expected price. Aggregate supply and demand are

$$
y_t=\frac{1}{2}\left(p_t-\mathbb{E}_{t-1}p_t\right)+\frac{1}{2}\left(p_t-\mathbb{E}_{t-2}p_t\right),\qquad y_t=m_t-p_t+v_t,
$$

with $v_t=\varepsilon_t+\delta\varepsilon_{t-1}$, $\varepsilon_t$ i.i.d. with mean zero and variance $\sigma^2>0$, and the feedback rule $m_t=g\,\varepsilon_{t-1}$, $g\in\mathbb{R}$.

**Theorem (Fischer 1977).** The rational expectations equilibrium output is

$$
y_t=\frac{1}{2}\varepsilon_t+\frac{1}{3}(\delta+g)\,\varepsilon_{t-1},
$$

so $\operatorname{var}(y_t)=\sigma^2\left(\frac{1}{4}+\frac{(\delta+g)^2}{9}\right)$ depends on $g$ and is minimized at $g=-\delta$. With one-period contracts only, output would equal $\frac{1}{2}\varepsilon_t$ for every $g$.

**Proof sketch.** Let $z_t=m_t+v_t$. Equating supply and demand and taking $\mathbb{E}_{t-2}$ and $\mathbb{E}_{t-1}$ gives $\mathbb{E}_{t-2}p_t=\mathbb{E}_{t-2}z_t$ and $y_t=\frac{1}{2}(z_t-\mathbb{E}_{t-1}z_t)+\frac{1}{3}(\mathbb{E}_{t-1}z_t-\mathbb{E}_{t-2}z_t)$.

## Depends on

- [Sargent-Wallace price-level indeterminacy under a peg](sargent-wallace-interest-peg.md)

## Proof depends on

None.

## Sources

- Stanley Fischer, Long-term contracts, rational expectations, and the optimal money supply rule, Journal of Political Economy 85(1), 191-205, 1977: [doi:10.1086/260551](https://doi.org/10.1086/260551)
