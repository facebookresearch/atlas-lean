# Compensating strategic externalities under independent types

Consider an *environment with single crossing and public concavity*: $X \subseteq \mathbb{R}$, $\partial^2 v_i/\partial x\,\partial\theta_i > 0$ for every $i$, $d$ is strictly increasing in each $\theta_i$, and for all $i$ and $j$ the derivatives $\partial^2 v_i/\partial x^2$ and $\partial^2 v_i/\partial x\,\partial\theta_j$ do not depend on $\theta$ and $d$ is linear in $\theta$ (Assumptions 1–2). As on [the public-concavity page](../belief-free-full-implementation-by-transfers/a-dominance-condition-for-belief-free-full-implementation-under-public-concavity.md), each $b_{ij} = \partial^2 v_i/\partial x\,\partial\theta_j$ is then a constant with $b_{ii} > 0$, each $\delta_i = \partial d/\partial\theta_i$ is a positive constant, and $W_i(m; \theta) = \delta_i\sum_j b_{ij}(\theta_j - m_j)$. Put $\hat L_i(m_{-i}) = \delta_i\sum_{j \neq i} b_{ij}\,m_j$, the total strategic externality on agent $i$ per unit of his report (13), and let $\hat t_i$ be the transfers $t^\rho_i$ for $L_i = \hat L_i$ and a function $\hat f_i$ given below (14), and suppose the agents' types are independent under a common prior, so that $B_{\theta_i} = \{p_{-i}\}$ for the prior marginal $p_{-i}$ on $\Theta_{-i}$. With $\hat f_i(\theta_i) = \mathbb{E}[\hat L_i(\theta_{-i}) \mid \theta_i]$, which is constant, the transfers

$$\hat t_i(m) = t^*_i(m) + \hat L_i(m_{-i})\,m_i - \int_{\underline\theta_i}^{m_i}\mathbb{E}\big[\hat L_i(\theta_{-i}) \mid s_i\big]\,ds_i \tag{14}$$

fully implement $d$ in interim dominant strategies: truthful reporting is each type's unique best reply whatever the opponents report.

## Proof sketch

By independence, $\hat f_i$ is constant and $(\hat L_i, \hat f_i)$ satisfies (6), with $\mathcal B \subseteq \mathcal B^{\hat\rho}$. Then $W_i(m_i, m_{-i}; \theta) - \hat f_i$ $= \delta_i\sum_j b_{ij}(\theta_j - m_j) - \hat f_i$ is strictly decreasing in $m_i$ because $\delta_i b_{ii} > 0$, and $\partial W_i/\partial m_j + \partial\hat L_i/\partial m_j$ $= -\delta_i b_{ij} + \delta_i b_{ij} = 0$ for $j \neq i$. The lemma on neutralized strategic externalities gives implementation in $\mathcal B^{\hat\rho}$-dominant strategies, and hence truthful reporting is the unique interim best reply to every conjecture under the prior.

## Depends on

- [Moment conditions and moment-condition transfers](moment-conditions-and-moment-condition-transfers.md)
- [A dominance condition for belief-free full implementation under public concavity](../belief-free-full-implementation-by-transfers/a-dominance-condition-for-belief-free-full-implementation-under-public-concavity.md)

## Proof depends on

- [Neutralized strategic externalities give dominant-strategy implementation](neutralized-strategic-externalities-give-dominant-strategy-implementation.md)

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section IV.A, Assumptions 1–2, equations (11)–(14) and Proposition 3 (pp. 2258–2260); Appendix, proof of Proposition 3.
