# Every experimentation contract has equivalent penalty and bonus forms

In the model of [contracting for experimentation with hidden ability and hidden effort](first-best-when-effort-or-ability-is-observable.md), an *action plan* under a contract $C = (T, W_0, \mathbf b, \mathbf l)$ is $\mathbf a = (a_1, \dots, a_T) \in \{0, 1\}^T$, where $a_t = 1$ means working in period $t$. The agent's and the principal's expected discounted payoffs at time zero, for type $\theta$, are

$$
U^\theta_0(C, \mathbf a) = W_0 + (1 - \beta_0) \sum_{t=1}^T \delta^t (l_t - a_t c) + \beta_0 \sum_{t=1}^T \delta^t \Big[\prod_{s<t} (1 - a_s \lambda_\theta)\Big] \big[a_t(\lambda_\theta b_t - c) + (1 - a_t \lambda_\theta)\, l_t\big],
$$

$$
\Pi^\theta_0(C, \mathbf a) = -W_0 - (1 - \beta_0) \sum_{t=1}^T \delta^t l_t + \beta_0 \sum_{t=1}^T \delta^t \Big[\prod_{s<t} (1 - a_s \lambda_\theta)\Big] \big[a_t \lambda_\theta (1 - b_t) - (1 - a_t \lambda_\theta)\, l_t\big].
$$

Two contracts with the same termination date are *equivalent* if they give the same $U^\theta_0$ and the same $\Pi^\theta_0$ for both types and every action plan. A *penalty contract* has $b_t = 0$ for all $t$, and is a *onetime-penalty contract* if also $l_t = 0$ for $t < T$; a *bonus contract* has $l_t = 0$ for all $t$, and is a *constant-bonus contract* if also $b_t$ does not depend on $t$.

**Theorem.** Every contract $C = (T, W_0, \mathbf b, \mathbf l)$ with $T \ge 1$ is equivalent to the penalty contract with

$$
\hat W_0 = W_0 + \delta b_1, \qquad \hat l_t = l_t - b_t + \delta b_{t+1} \ (t < T), \qquad \hat l_T = l_T - b_T,
$$

and to the bonus contract with

$$
\tilde W_0 = W_0 + \sum_{t=1}^T \delta^t l_t, \qquad \tilde b_t = b_t - \sum_{s=t}^T \delta^{s-t} l_s .
$$

In particular, when $\delta = 1$ the onetime-penalty contract $(T, W_0, l_T)$ is equivalent to the constant-bonus contract with up-front transfer $W_0 + l_T$ and bonus $-l_T$.

## Proof sketch

For a fixed type and action plan, both payoffs depend on the transfers only through the discounted transfer received when success first occurs in period $t$, namely $W_0 + \sum_{s<t} \delta^s l_s + \delta^t b_t$, and the discounted transfer when success never occurs, $W_0 + \sum_{s \le T} \delta^s l_s$: the agent's payoff is the expected discounted transfer minus the expected discounted effort cost, which does not involve the transfers, and the principal's is the expected discounted value of success minus the expected discounted transfer. Substituting the two formulas shows that both contracts induce the same discounted transfers in every event: for the penalty contract the sums telescope, and for the bonus contract the up-front transfer equals the no-success transfer and each $\delta^t \tilde b_t$ is the difference between the success-in-$t$ and no-success transfers. With $\delta = 1$ and $\mathbf b = 0$, $\mathbf l = (0, \dots, 0, l_T)$, the bonus formula gives $\tilde b_t = -l_T$ for every $t$ and $\tilde W_0 = W_0 + l_T$.

## Depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)

## Proof depends on

None: the proof is a direct computation.

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 2 (payoffs (1) and (2), bonus and penalty contracts, equivalence) and Proposition 1, with its proof in the Supplementary Appendix (p. SA-1), which treats contracts with lockouts more generally. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
