# The dynastic economy with bequests in the utility

Generations $t = 0, 1, 2, \dots$ each have measure $1$, live one period and are replaced by the next; there is no growth. Individual $ti$, of
dynasty $i$ in generation $t$, receives a pre-tax inheritance $b_{ti} \ge 0$ from generation $t - 1$ at the start of period $t$; the initial
distribution of $b_{0i}$ is given, and inheritances earn an exogenous gross return $R$ per generation. Individual $ti$ has an exogenous pre-tax
wage rate $w_{ti}$, drawn from a stationary ergodic distribution (draws may be correlated across generations), supplies labor $l_{ti}$ and earns
$y_{Lti} = w_{ti} l_{ti}$.

The government levies a linear labor tax at rate $\tau_{Lt}$, a linear tax at rate $\tau_{Bt}$ on capitalized bequests and pays a lump-sum grant
$E_t$. Individual $ti$ has a utility function $V_{ti}(c, b, l)$, increasing in consumption $c$ and in net-of-tax capitalized bequests left
$b = R\,b_{t+1,i}(1 - \tau_{B,t+1})$ and decreasing in labor $l$, with $V_{ti}$ drawn from an ergodic distribution, and chooses
$l_{ti}, c_{ti}, b_{t+1,i} \ge 0$ to maximize $V_{ti}\big(c_{ti}, R\,b_{t+1,i}(1 - \tau_{B,t+1}), l_{ti}\big)$ subject to

$$c_{ti} + b_{t+1,i} = R\,b_{ti}(1 - \tau_{Bt}) + w_{ti} l_{ti}(1 - \tau_{Lt}) + E_t.$$

Aggregate bequests received and labor income in generation
$t$ are $b_t$ and $y_{Lt}$.

The model assumes that, under constant tax rates and grant, the economy converges to a unique ergodic steady-state equilibrium,
independent of the initial distribution of bequests, in which every individual solves the problem above. In the steady state the
government chooses $(E, \tau_L, \tau_B)$ subject to period-by-period budget balance $E = \tau_B R\,b_t + \tau_L\,y_{Lt}$ to maximize social welfare

$$\int_i \omega_{ti}\,V_{ti}\big(R\,b_{ti}(1 - \tau_B) + w_{ti} l_{ti}(1 - \tau_L) + E - b_{t+1,i},\ R\,b_{t+1,i}(1 - \tau_B),\ l_{ti}\big)$$

with Pareto weights
$\omega_{ti} \ge 0$.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Thomas Piketty and Emmanuel Saez, "A Theory of Optimal Inheritance Taxation", *Econometrica* 81(5) (2013), 1851–1886, <https://doi.org/10.3982/ECTA10712>, Section 2.1 (the generations, inheritances, return $R$, wages and labor, taxes and grant, utility, the individual problem (1),
  and the assumed convergence to a unique ergodic steady state) and Section 2.2 (the budget balance and social welfare (2)).
