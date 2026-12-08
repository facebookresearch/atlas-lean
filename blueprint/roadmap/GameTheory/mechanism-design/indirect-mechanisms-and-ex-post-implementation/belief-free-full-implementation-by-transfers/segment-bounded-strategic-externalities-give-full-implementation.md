# Limited strategic externalities give full implementation

In the environment of [full implementation under belief restrictions](full-implementation-under-belief-restrictions.md), let $(d, t)$ be [strictly $\mathcal B$-incentive compatible](../full-implementation-via-moment-conditions/moment-conditions-and-moment-condition-transfers.md), with twice continuously differentiable transfers, and such that for every $i$, $\theta_i$ and $\mu \in C^{\mathcal B}_{\theta_i}$ the expected payoff $m_i \mapsto \int U_i(m_i, m_{-i}; \theta)\,d\mu$ is strictly concave. If for all $i$, $\theta_i$, $\mu \in C^{\mathcal B}_{\theta_i}$ and $m_i, m_i' \in M_i$

$$\Big| \int \frac{\partial^2 U_i}{\partial m_i^2}(m_i', m_{-i}; \theta)\, d\mu \Big| > \int \sum_{j \neq i} \Big|\frac{\partial^2 U_i}{\partial m_i\, \partial m_j}(m_i, m_{-i}; \theta)\Big|\, d\mu,$$

then $(d, t)$ achieves full $\mathcal B$-implementation.

## Depends on

- [Full implementation under belief restrictions](full-implementation-under-belief-restrictions.md)
- [Moment conditions and moment-condition transfers](../full-implementation-via-moment-conditions/moment-conditions-and-moment-condition-transfers.md)

## Proof depends on

None.

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section II, Theorem 1 and condition (7) (pp. 2251–2252), and Appendix, proof of Theorem 1.
