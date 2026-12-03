# The unemployment insurance problem with biased beliefs

An agent with an increasing, concave Bernoulli utility $u$ and discount factor $\beta$ lives two periods. In period one she is
employed at wage $w$, pays a tax $\tau$ and saves $s \in [0, w]$ at interest rate $r$. In period two she is displaced and finds a job with
probability $\pi(e)$ after search effort $e \ge 0$, which costs $e$ in utility; she then consumes $c_e = w - \tau + (1 + r)s$,
and otherwise $c_u = b + (1 + r)s$, where $b$ is the unemployment benefit; $c_0 = w - \tau - s$. The true probability $\pi$ and
the agent's perceived probability $\hat\pi$, both with values in $[0, 1]$, are differentiable, increasing and concave in $e$, and $\pi$ is twice
differentiable with $\pi'' < 0$. The agent is
*baseline-optimistic* (*pessimistic*) if $\hat\pi(e) \ge (\le)\ \pi(e)$ for all $e \ge 0$, and *control-optimistic*
(*pessimistic*) if $\hat\pi'(e) \ge (\le)\ \pi'(e)$ for all $e \ge 0$.

The agent chooses $(e, s)$ to maximize her perceived expected utility
$u(c_0) + \beta[\hat\pi(e) u(c_e) + (1 - \hat\pi(e)) u(c_u) - e]$; at an interior solution
$\hat\pi'(e)[u(c_e) - u(c_u)] = 1$ and

$$-u'(c_0) + \beta(1 + r)\{\hat\pi(e)[u'(c_e) - u'(c_u)] + u'(c_u)\} = 0.$$

The planner knows both beliefs and chooses
$(b, \tau)$ to maximize the agent's true expected utility $U(b, \tau) = u(c_0) + \beta[\pi(e) u(c_e) + (1 - \pi(e)) u(c_u) - e]$
subject to these two conditions and the budget constraint $\tau + \frac{1}{1 + r}[\pi(e)\tau - (1 - \pi(e))\,b] = 0$. As in the source,
it is assumed that there is an interval $B$ of benefit levels $b \ge 0$ on which the two conditions and the budget constraint have a solution
with interior effort $e > 0$ and savings $s \in (0, w)$, given by differentiable functions $\tilde\tau(b)$, $\tilde e(b)$ and $\tilde s(b)$ with
$\tilde\tau'(b) > 0$, $\tilde e'(b) \le 0$ and $\tilde s'(b) \le 0$ on $B$. $B$ contains no $b \ge w$ (a consequence derived here, which the source does
not state): the budget constraint gives $\tilde\tau(b) = (1 - \pi(\tilde e))\,b/(1 + r + \pi(\tilde e)) \ge 0$ when $1 + r > 0$, so $b \ge w$ gives
$c_e - c_u = w - \tilde\tau(b) - b \le 0$, hence $u(c_e) \le u(c_u)$ and the first condition $\hat\pi'(e)[u(c_e) - u(c_u)] = 1$ fails because
$\hat\pi' \ge 0$. For $b \in B$ where $\pi(\tilde e(b)) < 1$, the elasticity of unemployment is

$$\varepsilon_{1-\pi, b} = \frac{d(1 - \pi(\tilde e(b)))}{db}\,\frac{b}{1 - \pi(\tilde e(b))},$$

and the average discounted marginal
utility when employed is

$$\bar u'(c_e) = [u'(c_0) + \beta\pi(\tilde e) u'(c_e)]/[1 + \beta\pi(\tilde e)].$$

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Johannes Spinnewijn, "Unemployed but Optimistic: Optimal Insurance Design with Biased Beliefs", *Journal of the European Economic Association* 13(1) (2015), 130–167, <https://doi.org/10.1111/jeea.12099>, Section 2 (the model, Definitions 1 and 2, the agent's problem and conditions (ICe), (ICs)) and Section 3.1 (the
  planner's problem, (BC), equation (2) and the definition of the average marginal utility after (4)). $\pi(\tilde e(b)) < 1$ is added so that the elasticity is defined.
  Source version: the author's accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 59165, <https://eprints.lse.ac.uk/59165/>; the section, definition and equation locators above were read there.
