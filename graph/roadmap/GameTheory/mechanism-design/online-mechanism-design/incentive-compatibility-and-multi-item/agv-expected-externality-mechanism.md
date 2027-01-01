# AGV expected-externality mechanism

D'Aspremont, Gérard-Varet and Arrow showed that with independent types the efficient decision can be implemented in Bayesian equilibrium with an exactly balanced budget, by paying each agent the expected externality its report creates for the others.

**Setting.** Use the setting of [expected-externality transfers](expected-externality-transfers.md): $n\ge 2$ agents, independent types $t_i\in T_i$, private values $v_i(k,t_i)$ over a finite set $K$ of decisions, quasilinear utility, an efficient selection $k^*$ and the transfers $m_i(t)=\xi_i(t_i)-\frac{1}{n-1}\sum_{j\ne i}\xi_j(t_j)$.

**Theorem (d'Aspremont and Gérard-Varet 1979; Arrow 1979).** In the direct mechanism that, on reports $\hat t$, chooses $k^*(\hat t)$ and pays $m_i(\hat t)$, truthful reporting is a Bayesian equilibrium, and

$$
\sum_{i=1}^n m_i(\hat t)=0\qquad\text{for every report profile }\hat t .
$$

**Proof.** If the others report truthfully, type $t_i$ reporting $s_i$ obtains

$$
\mathbb{E}_{t_{-i}}\Bigl[v_i\bigl(k^*(s_i,t_{-i}),t_i\bigr)+\sum_{j\ne i}v_j\bigl(k^*(s_i,t_{-i}),t_j\bigr)\Bigr]-\frac{1}{n-1}\sum_{j\ne i}\mathbb{E}_{t_j}\bigl[\xi_j(t_j)\bigr].
$$

By independence the expectation is over the same distribution for every report, and the last term does not depend on $s_i$. For each $t_{-i}$ the bracket is total welfare at decision $k^*(s_i,t_{-i})$, maximized by $k^*(t_i,t_{-i})$, so $s_i=t_i$ is optimal. Budget balance is the identity proved for the transfers.

## Depends on

- [Expected-externality (AGV) transfers](expected-externality-transfers.md)

## Proof depends on

None.

## Sources

- [d'Aspremont and Gérard-Varet, Incentives and incomplete information, Journal of Public Economics 11 (1979)](https://doi.org/10.1016/0047-2727(79)90043-4)
