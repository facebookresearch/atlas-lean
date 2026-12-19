# Expected-externality (AGV) transfers

Expected-externality transfers pay each agent the expected welfare that its report generates for the others under the efficient decision rule and charge it an equal share of the others' payments, so that the transfers sum to zero at every type profile.

**Setting.** There are $n\ge 2$ agents and a finite set $K$ of decisions. Agent $i$ has a type $t_i\in T_i$, types are drawn independently, and agent $i$ has quasilinear utility $v_i(k,t_i)+m_i$, where $v_i(k,\cdot)$ is integrable and $m_i\in\mathbb{R}$ is a transfer received. An efficient rule is a fixed measurable selection

$$
k^*(t)\in\arg\max_{k\in K}\sum_{j=1}^n v_j(k,t_j).
$$

**Definition (Expected-externality transfers).** For each agent $i$ let

$$
\xi_i(t_i)=\mathbb{E}_{t_{-i}}\Bigl[\sum_{j\ne i}v_j\bigl(k^*(t_i,t_{-i}),t_j\bigr)\Bigr],
$$

the expectation taken over $t_{-i}$ under the independent prior, and set

$$
m_i(t)=\xi_i(t_i)-\frac{1}{n-1}\sum_{j\ne i}\xi_j(t_j).
$$

**Budget balance.** Summing over agents, each $\xi_j(t_j)$ appears once with coefficient $1$ and $n-1$ times with coefficient $-1/(n-1)$, so

$$
\sum_{i=1}^n m_i(t)=0\qquad\text{for every type profile }t .
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- [d'Aspremont and Gérard-Varet, Incentives and incomplete information, Journal of Public Economics 11 (1979)](https://doi.org/10.1016/0047-2727(79)90043-4)
- [Williams, A characterization of efficient, Bayesian incentive compatible mechanisms, Economic Theory 14 (1999), 155-180](https://doi.org/10.1007/s001990050286)
