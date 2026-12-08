# Single crossing makes the canonical mechanism ex post incentive compatible

There are agents $I = \{1,\dots,n\}$, a compact convex set $X$ of allocations in a Euclidean space, and payoff types $\theta_i \in \Theta_i = [\underline\theta_i, \bar\theta_i]$ $\subseteq \mathbb{R}$. Agent $i$'s utility is $v_i(x,\theta) + t_i$ with $v_i$ three times continuously differentiable. An allocation rule $d : \Theta \to X$ is twice continuously differentiable and responsive: for every $i$ and $\theta_i \neq \theta_i'$ some $\theta_{-i}$ has $d(\theta_i,\theta_{-i}) \neq d(\theta_i',\theta_{-i})$. A direct mechanism $(d,t)$ asks each agent to report $m_i \in \Theta_i$, chooses $d(m)$ and pays twice continuously differentiable, bounded transfers $t_i(m)$, giving ex post payoffs $U_i(m;\theta) = v_i(d(m),\theta) + t_i(m)$.

Let $X \subseteq \mathbb{R}$ and suppose the single-crossing condition $\partial^2 v_i/\partial x\,\partial\theta_i(x,\theta) > 0$ holds for all $i$, $x$ and $\theta$. Then the canonical direct mechanism $(d, t^*)$ is strictly ex post incentive compatible if and only if $d$ is strictly increasing in each $\theta_i$.

## Proof sketch

In the canonical mechanism the derivative of agent $i$'s ex post payoff in his report is

$$
W_i(m;\theta) = \big(\frac{\partial v_i}{\partial x}(d(m),\theta) - \frac{\partial v_i}{\partial x}(d(m),m)\big)\frac{\partial d}{\partial \theta_i}(m)
$$

; when the others report truthfully, single crossing gives it the sign of $(\theta_i - m_i)\,\frac{\partial d}{\partial\theta_i}(m)$, so truth is the unique best reply exactly when $d$ is strictly increasing in $\theta_i$.

## Depends on

- [Ex post incentive-compatible transfers are canonical up to others' reports](ex-post-incentive-compatible-transfers-are-canonical-up-to-others-reports.md)

## Proof depends on

None.

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section IV.A, Assumption 1, Lemma 2 and its proof (equation (B3)) in the Appendix.
