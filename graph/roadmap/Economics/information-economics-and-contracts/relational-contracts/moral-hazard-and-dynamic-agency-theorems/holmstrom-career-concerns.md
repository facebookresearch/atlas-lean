# Holmström career concerns

When the market learns a manager's ability from output and pays expected output, reputational concerns alone induce effort, and equilibrium effort declines over time as beliefs about ability become precise.

**Setting.** Ability $\eta\sim N(m_1,1/h_1)$ with $h_1>0$. In period $t\ge1$ output is $y_t=\eta+a_t+\varepsilon_t$ with $\varepsilon_t\sim N(0,1/h_\varepsilon)$ i.i.d., $h_\varepsilon>0$, independent of $\eta$. A competitive risk-neutral market pays $w_t=\mathbb{E}[y_t\mid y_1,\dots,y_{t-1}]$ computed with the equilibrium effort $a_t^*$. The risk-neutral manager maximizes $\sum_{t\ge1}\beta^{t-1}(w_t-g(a_t))$ with $\beta\in(0,1)$, $a_t\ge0$, and $g$ strictly convex, differentiable, $g'(0)=0$, $g'(a)\to\infty$.

**Theorem (Holmström 1999).** The unique pure-strategy equilibrium effort sequence is deterministic and satisfies

$$
g'(a_t^*)=\sum_{k=1}^{\infty}\beta^{k}\frac{h_\varepsilon}{h_1+(t+k-1)h_\varepsilon},\qquad t\ge1 .
$$

The right side is strictly decreasing in $t$ and tends to $0$, so $a_t^*$ is strictly decreasing with $a_t^*\to0$.

**Conventions.** The posterior precision before period $s$ is $h_s=h_1+(s-1)h_\varepsilon$, and a unit increase in $y_t$ raises the posterior mean of ability before period $s>t$ by $h_\varepsilon/h_s$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Holmström (1999), Managerial Incentive Problems: A Dynamic Perspective, Review of Economic Studies 66, 169–182](https://doi.org/10.1111/1467-937x.00083)
