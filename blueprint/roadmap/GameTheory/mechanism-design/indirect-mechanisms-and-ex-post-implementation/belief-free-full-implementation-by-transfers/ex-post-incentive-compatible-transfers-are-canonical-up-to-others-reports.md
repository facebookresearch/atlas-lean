# Ex post incentive-compatible transfers are canonical up to others' reports

There are agents $I = \{1,\dots,n\}$, a compact convex set $X$ of allocations in a Euclidean space, and payoff types $\theta_i \in \Theta_i = [\underline\theta_i, \bar\theta_i]$ $\subseteq \mathbb{R}$. Agent $i$'s utility is $v_i(x,\theta) + t_i$ with $v_i$ three times continuously differentiable. An allocation rule $d : \Theta \to X$ is twice continuously differentiable and responsive: for every $i$ and $\theta_i \neq \theta_i'$ some $\theta_{-i}$ has $d(\theta_i,\theta_{-i}) \neq d(\theta_i',\theta_{-i})$. A direct mechanism $(d,t)$ asks each agent to report $m_i \in \Theta_i$, chooses $d(m)$ and pays twice continuously differentiable, bounded transfers $t_i(m)$, giving ex post payoffs $U_i(m;\theta) = v_i(d(m),\theta) + t_i(m)$.

The *canonical transfers* are

$$t^*_i(m) = -v_i(d(m), m) + \int_{\underline\theta_i}^{m_i} \frac{\partial v_i}{\partial \theta_i}\big(d(s_i, m_{-i}), s_i, m_{-i}\big)\,ds_i ,$$

and $(d, t^*)$ is the *canonical direct mechanism*. If a differentiable direct mechanism $(d,t)$ is ex post incentive compatible, then for every agent $i$ there is a function $\tau_i : \Theta_{-i} \to \mathbb{R}$ with $t_i(m) = t^*_i(m) + \tau_i(m_{-i})$ for every report profile $m$.

## Proof sketch

Ex post incentive compatibility makes truthful reporting satisfy the first-order condition

$$
\frac{\partial v_i}{\partial x}(d(\theta),\theta)\cdot\frac{\partial d}{\partial \theta_i}(\theta) + \frac{\partial t_i}{\partial m_i}(\theta) = 0
$$

at every state; integrating in the own report over $[\underline\theta_i, m_i]$, by the fundamental theorem of calculus for continuously differentiable functions, determines $t_i$ up to a function of the others' reports, and the canonical transfers solve the same equation.

## Depends on

- [Full implementation under belief restrictions](full-implementation-under-belief-restrictions.md)

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section III.A, equation (8), Lemma 1 and its proof in the Appendix.
