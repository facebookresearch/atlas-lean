# The disability insurance problem with private disability

An agent lives for $T \ge 2$ periods with utility $\sum_{t=1}^T \beta^{t-1}\mathbb{E}[u(c_t) + v(l_t)]$, where $0 < \beta < 1$, $u$ is twice differentiable on $(0, \infty)$ with
$u' > 0$ and $u'' < 0$, and $v$ is decreasing with $v(0) = 0$. In each period an able agent with skill $\theta_t > 0$ produces $y_t = \theta_t l_t$;
disability makes the skill $0$ and is absorbing. With $p_t$ the probability of being able at $t$ given able at $t - 1$ ($p_1$ the probability of being
able at $t = 1$), $P_t = p_1 \cdots p_t$ and $P_{s,t} = p_s \cdots p_t$ ($P_{s,t} = 1$ if $s > t$), an *allocation* $(c, l, x)$ gives consumption $c_t \ge 0$ and labour $l_t \ge 0$ to
an able agent at age $t$, and consumption $x^s_t \ge 0$ at age $t \ge s$ to an agent who became disabled at age $s$. Disability and labour are private;
output $y_t$ is observed. With interest rate $R$, wage $w$ and $\beta = 1/(1 + R)$, the allocation is *feasible* if

$$\sum_{t=1}^T \beta^{t-1}P_t c_t + \sum_{s=1}^T \sum_{t=s}^T P_{s-1}(1 - p_s)\,\beta^{t-1}x^s_t \le \sum_{t=1}^T \beta^{t-1}P_t\,w\,\theta_t l_t,$$

and *incentive compatible* if for every $s$, an able agent at $s - 1$ who becomes able at $s$ prefers working from $s$ on to claiming disability
at $s$:

$$\sum_{t=s}^T \beta^{t-s}P_{s+1,t}\,[u(c_t) + v(l_t)] + \sum_{t=s+1}^T \sum_{i=t}^T P_{s+1,t-1}(1 - p_t)\,\beta^{i-s}u(x^t_i) \ge \sum_{t=s}^T \beta^{t-s}u(x^s_t).$$

The planner's problem (P) maximizes

$$\sum_t \beta^{t-1}P_t[u(c_t) + v(l_t)] + \sum_s \sum_{t \ge s} P_{s-1}(1 - p_s)\beta^{t-1}u(x^s_t)$$

over feasible, incentive-compatible
allocations.

## Depends on

None: the definitions use only real numbers and sums.

## Proof depends on

None: a definition has no proof.

## Sources

- Mikhail Golosov and Aleh Tsyvinski, "Designing Optimal Disability Insurance: A Case for Asset Testing", *Journal of Political Economy* 114(2) (2006), 257–279, <https://doi.org/10.1086/500549>, Section II (the setup, the feasibility condition (1), the incentive constraints (2) and the program (P)). The page states $T \ge 2$ and the source's $u' > 0$, $u'' < 0$ as standing assumptions.
  Version read: the publisher-typeset article (header "Journal of Political Economy, 2006, vol. 114, no. 2", from page 257).
