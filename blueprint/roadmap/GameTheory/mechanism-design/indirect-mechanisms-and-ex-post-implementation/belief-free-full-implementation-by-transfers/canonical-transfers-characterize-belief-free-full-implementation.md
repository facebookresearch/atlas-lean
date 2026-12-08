# Canonical transfers characterize belief-free full implementation

There are agents $I = \{1,\dots,n\}$, a compact convex set $X$ of allocations in a Euclidean space, and payoff types $\theta_i \in \Theta_i = [\underline\theta_i, \bar\theta_i]$ $\subseteq \mathbb{R}$. Agent $i$'s utility is $v_i(x,\theta) + t_i$ with $v_i$ three times continuously differentiable. An allocation rule $d : \Theta \to X$ is twice continuously differentiable and responsive: for every $i$ and $\theta_i \neq \theta_i'$ some $\theta_{-i}$ has $d(\theta_i,\theta_{-i}) \neq d(\theta_i',\theta_{-i})$. A direct mechanism $(d,t)$ asks each agent to report $m_i \in \Theta_i$, chooses $d(m)$ and pays twice continuously differentiable, bounded transfers $t_i(m)$, giving ex post payoffs $U_i(m;\theta) = v_i(d(m),\theta) + t_i(m)$.

An allocation rule $d$ is belief-free fully implementable by a differentiable direct mechanism if and only if the canonical direct mechanism $(d, t^*)$ belief-free fully implements it.

## Proof sketch

The "if" direction is immediate. Conversely, a mechanism that belief-free fully implements $d$ is strictly ex post incentive compatible, so its transfers equal the canonical ones plus terms $\tau_i(m_{-i})$ that do not depend on the agent's own report; these terms change no best reply to any conjecture, so the rationalizable reports of the two mechanisms coincide.

## Depends on

- [Full implementation under belief restrictions](full-implementation-under-belief-restrictions.md)

## Proof depends on

- [Ex post incentive-compatible transfers are canonical up to others' reports](ex-post-incentive-compatible-transfers-are-canonical-up-to-others-reports.md)

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section III.A, Proposition 1 and its proof in the Appendix.
