# Thomas–Worrall immiseration

In the optimal long-term insurance contract between a risk-neutral lender and a risk-averse agent whose i.i.d. income is private, the agent's promised utility drifts to minus infinity almost surely.

**Setting.** Income $\theta_t$ is i.i.d. on $\{\theta_1<\dots<\theta_S\}$, $S\ge2$, with probabilities $\pi_s>0$, observed only by the agent. A risk-neutral principal pays transfers $b_t\in\mathbb{R}$ based on reports. The agent's utility is $\sum_t\beta^tu(\theta_t+b_t)$ with $\beta\in(0,1)$ and $u:(\underline{c},\infty)\to\mathbb{R}$, $\underline{c}\in[-\infty,\infty)$, strictly increasing, strictly concave, continuously differentiable, $\sup u<\infty$ and $u(c)\to-\infty$ as $c\downarrow\underline{c}$. The principal has full commitment, and contracts induce truthful reporting.

**Theorem (Thomas and Worrall 1990).** In every optimal contract the agent's promised utility $w_t$ satisfies $w_t\to-\infty$ almost surely, and $u(\theta_t+b_t)\to-\infty$ almost surely.

## Expansion

- Formulate the problem recursively with promised utility as state and show the principal's value $V$ is strictly concave and differentiable.
- The envelope and first-order conditions make $V'(w_t)$ a martingale, which converges almost surely.
- Truth telling forces continuation utilities to spread across income reports at every interior $w$, so the only possible limit is the lower end of the utility range.

## Depends on

- [Repeated moral-hazard model with promised utility](repeated-moral-hazard-model.md)

## Proof depends on

- [Spear–Srivastava recursive repeated moral hazard](spear-srivastava-recursive-contract.md)

## Sources

- [Thomas and Worrall (1990), Income Fluctuation and Asymmetric Information: An Example of a Repeated Principal-Agent Problem, Journal of Economic Theory 51, 367–390](https://doi.org/10.1016/0022-0531(90)90023-d)
