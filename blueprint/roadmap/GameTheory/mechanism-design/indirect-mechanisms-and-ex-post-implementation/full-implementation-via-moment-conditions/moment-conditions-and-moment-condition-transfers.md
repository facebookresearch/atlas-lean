# Moment conditions and moment-condition transfers

In the environment of [full implementation under belief restrictions](../belief-free-full-implementation-by-transfers/full-implementation-under-belief-restrictions.md), a *$\mathcal B$-consistent moment condition* is a collection $\rho = (L_i, f_i)_{i \in I}$ of twice continuously differentiable functions $L_i : \Theta_{-i} \to \mathbb{R}$ and $f_i : \Theta_i \to \mathbb{R}$ such that

$$\int_{\Theta_{-i}} L_i(\theta_{-i})\,db_i = f_i(\theta_i) \quad \text{for all } i,\ \theta_i \text{ and } b_i \in B_{\theta_i}; \tag{6}$$

that is, under $\mathcal B$ it is common knowledge that agent $i$'s expectation of $L_i$ varies with his type as $f_i$. Write $\varrho(\mathcal B)$ for the set of such collections, and $\mathcal B^\rho$ for the belief restrictions with $B^\rho_{\theta_i}$ $= \{b_i \in \Delta(\Theta_{-i}) : \int L_i\,db_i = f_i(\theta_i)\}$, in which only common knowledge of $\rho$ is kept; so $B_{\theta_i} \subseteq B^\rho_{\theta_i}$. For $\varepsilon \ge 0$, $\varrho(\mathcal B, \varepsilon)$ is the set of $\rho$ with $\int L_i\,db_i$ $\in [f_i(\theta_i) - \varepsilon, f_i(\theta_i) + \varepsilon]$ for all $i$, $\theta_i$ and $b_i \in B_{\theta_i}$.

A direct mechanism is *strictly $\mathcal B$-incentive compatible* if, for every agent and type, the truthful report is the unique best reply to every conjecture in $C^{\mathcal B}_{\theta_i}$ that puts probability one on the opponents reporting truthfully. A transfer scheme implements $d$ in *$\mathcal B$-dominant strategies* if one round of deletion already leaves only the truth, $R^{i,1}(\theta_i) = \{\theta_i\}$ for all $i$ and $\theta_i$.

Let $t^*$ be the [canonical transfers](../belief-free-full-implementation-by-transfers/ex-post-incentive-compatible-transfers-are-canonical-up-to-others-reports.md) and

$$W_i(m; \theta) = \Big(\frac{\partial v_i}{\partial x}(d(m), \theta) - \frac{\partial v_i}{\partial x}(d(m), m)\Big) \cdot \frac{\partial d}{\partial\theta_i}(m),$$

the derivative of agent $i$'s payoff in the canonical mechanism with respect to his report. For functions $L_i$ and $f_i$ as above, the *moment-condition transfers* are

$$t^\rho_i(m) = t^*_i(m) + L_i(m_{-i})\,m_i - \int_{\underline\theta_i}^{m_i} f_i(s_i)\,ds_i, \tag{10}$$

so that in the mechanism $(d, t^\rho)$ the derivative of $U_i(m; \theta) = v_i(d(m), \theta) + t^\rho_i(m)$ with respect to $m_i$ is $W_i(m; \theta) + L_i(m_{-i}) - f_i(m_i)$.

## Depends on

- [Full implementation under belief restrictions](../belief-free-full-implementation-by-transfers/full-implementation-under-belief-restrictions.md)
- [Ex post incentive-compatible transfers are canonical up to others' reports](../belief-free-full-implementation-by-transfers/ex-post-incentive-compatible-transfers-are-canonical-up-to-others-reports.md)

## Proof depends on

None.

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section I.B, Definition 1 and the restrictions $\mathcal B^\rho$; Section II, Definitions 3–4; Section III.A, the canonical transfers (8) and $W_i$; Section III.B, the transfers (10) and the derivative formula following them; Section IV.B, the sets $\varrho(\mathcal B, \varepsilon)$.
