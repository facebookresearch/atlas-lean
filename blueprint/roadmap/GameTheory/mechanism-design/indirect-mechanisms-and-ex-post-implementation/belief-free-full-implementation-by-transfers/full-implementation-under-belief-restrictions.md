# Full implementation under belief restrictions

There are agents $I = \{1,\dots,n\}$, a compact convex set $X$ of allocations in a Euclidean space, and payoff types $\theta_i \in \Theta_i = [\underline\theta_i, \bar\theta_i]$ $\subseteq \mathbb{R}$. Agent $i$'s utility is $v_i(x,\theta) + t_i$ with $v_i$ three times continuously differentiable. An allocation rule $d : \Theta \to X$ is twice continuously differentiable and responsive: for every $i$ and $\theta_i \neq \theta_i'$ some $\theta_{-i}$ has $d(\theta_i,\theta_{-i}) \neq d(\theta_i',\theta_{-i})$. A direct mechanism $(d,t)$ asks each agent to report $m_i \in \Theta_i$, chooses $d(m)$ and pays twice continuously differentiable, bounded transfers $t_i(m)$, giving ex post payoffs $U_i(m;\theta) = v_i(d(m),\theta) + t_i(m)$.

*Belief restrictions* are a commonly known collection $\mathcal{B} = ((B_{\theta_i})_{\theta_i \in \Theta_i})_{i \in I}$ of nonempty convex sets $B_{\theta_i} \subseteq \Delta(\Theta_{-i})$ varying continuously in $\theta_i$; the *belief-free* restrictions $\mathcal{B}^{BF}$ have $B_{\theta_i} = \Delta(\Theta_{-i})$. For type $\theta_i$ the consistent conjectures are

$$
C^{\mathcal{B}}_{\theta_i} = \{\mu \in \Delta(M_{-i} \times \Theta_{-i}) : \mathrm{marg}_{\Theta_{-i}}\mu \in B_{\theta_i}\}
$$

, and $BR_{\theta_i}(\mu)$ is the set of reports maximizing $\int U_i(m_i, m_{-i}; \theta)\,d\mu$. *$\mathcal{B}$-rationalizability* starts from $R^{i,0} = \Theta_i \times M_i$ and keeps in round $k$ the pairs $(\theta_i, m_i)$ with $m_i \in BR_{\theta_i}(\mu)$ for some $\mu \in C^{\mathcal{B}}_{\theta_i}$ concentrated on $\prod_{j \neq i} R^{j,k-1}$; the transfer scheme $t$ *$\mathcal{B}$-implements* $d$ if the only surviving report of every type is the truth. *Belief-free full implementation* is $\mathcal{B}^{BF}$-implementation. The mechanism is *strictly ex post incentive compatible* (EPIC) if each agent's truthful report is his unique best reply at every state when the others report truthfully.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section I (model, belief restrictions) and Section II (Definitions 2–4).
