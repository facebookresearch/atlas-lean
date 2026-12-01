# The unemployment insurance problem with biased beliefs

An agent with an increasing, concave Bernoulli utility $u$ and discount factor $\beta$ lives two periods. In period one she is
employed at wage $w$, pays a tax $\tau$ and saves $s$ at interest rate $r$. In period two she is displaced and finds a job with
probability $\pi(e)$ after search effort $e \ge 0$, which costs $e$ in utility; she then consumes $c_e = w - \tau + (1 + r)s$,
and otherwise $c_u = b + (1 + r)s$, where $b$ is the unemployment benefit; $c_0 = w - \tau - s$. The true probability $\pi$ and
the agent's perceived probability $\hat\pi$, both with values in $[0, 1]$, are increasing and concave in $e$. The agent is
*baseline-optimistic* (*pessimistic*) if $\hat\pi(e) \ge (\le)\ \pi(e)$ for all $e \ge 0$, and *control-optimistic*
(*pessimistic*) if $\hat\pi'(e) \ge (\le)\ \pi'(e)$ for all $e \ge 0$.

The agent chooses $(e, s)$ to maximize her perceived expected utility
$u(c_0) + \beta[\hat\pi(e) u(c_e) + (1 - \hat\pi(e)) u(c_u) - e]$; at an interior solution
$\hat\pi'(e)[u(c_e) - u(c_u)] = 1$ and
$-u'(c_0) + \beta(1 + r)\{\hat\pi(e)[u'(c_e) - u'(c_u)] + u'(c_u)\} = 0$. The planner knows both beliefs and chooses
$(b, \tau)$ to maximize the agent's true expected utility $U(b, \tau) = u(c_0) + \beta[\pi(e) u(c_e) + (1 - \pi(e)) u(c_u) - e]$
subject to these two conditions and the budget constraint $\tau + \frac{1}{1 + r}[\pi(e)\tau - (1 - \pi(e))\,b] = 0$. For each $b$
the constraints determine a tax $\tilde\tau(b)$, effort $\tilde e(b)$ and savings $\tilde s(b)$. The elasticity of unemployment is
$\varepsilon_{1-\pi, b} = \frac{d(1 - \pi(\tilde e(b)))}{db}\,\frac{b}{1 - \pi(\tilde e(b))}$, and the average discounted marginal
utility when employed is $\bar u'(c_e) = [u'(c_0) + \beta\pi(\tilde e) u'(c_e)]/[1 + \beta\pi(\tilde e)]$.


## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Johannes Spinnewijn, "Unemployed but Optimistic: Optimal Insurance Design with Biased Beliefs", *Journal of the European Economic Association* 13(1) (2015), 130–167, <https://doi.org/10.1111/jeea.12099>, Section 2 (the model, Definitions 1 and 2, the agent's problem and conditions (ICe), (ICs)) and Section 3.1 (the
  planner's problem, (BC), equation (2) and the definition of the average marginal utility after (4)).
