# Conditional expectations suffice for dominant-strategy implementation

Consider an *environment with single crossing and public concavity*: $X \subseteq \mathbb{R}$, $\partial^2 v_i/\partial x\,\partial\theta_i > 0$ for every $i$, $d$ is strictly increasing in each $\theta_i$, and for all $i$ and $j$ the derivatives $\partial^2 v_i/\partial x^2$ and $\partial^2 v_i/\partial x\,\partial\theta_j$ do not depend on $\theta$ and $d$ is linear in $\theta$ (Assumptions 1–2). As on [the public-concavity page](../belief-free-full-implementation-by-transfers/a-dominance-condition-for-belief-free-full-implementation-under-public-concavity.md), each $b_{ij} = \partial^2 v_i/\partial x\,\partial\theta_j$ is then a constant with $b_{ii} > 0$, each $\delta_i = \partial d/\partial\theta_i$ is a positive constant, and $W_i(m; \theta) = \delta_i\sum_j b_{ij}(\theta_j - m_j)$. Put $\hat L_i(m_{-i}) = \delta_i\sum_{j \neq i} b_{ij}\,m_j$, the total strategic externality on agent $i$ per unit of his report (13), and let $\hat t_i$ be the transfers $t^\rho_i$ for $L_i = \hat L_i$ and a function $\hat f_i$ given below (14), with supermodular valuations ($0 < b_{ij} < \infty$ for all $i$ and $j$). Let the belief restrictions $\bar{\mathcal B}$ keep only common knowledge of the conditional expectations $\mathbb{E}(\theta_j \mid \theta_i) = \phi_{j|i}(\theta_i)$:

$$
\bar B_{\theta_i} = \{b \in \Delta(\Theta_{-i}) : \int\theta_j\,db = \phi_{j|i}(\theta_i) \text{ for all } j \neq i\}
$$

, assumed nonempty. If every $\phi_{j|i}$ is differentiable and nondecreasing, then the transfers (14), with $\mathbb{E}[\hat L_i(\theta_{-i}) \mid s_i] = \hat f_i(s_i) :$ $= \delta_i\sum_{j \neq i} b_{ij}\,\phi_{j|i}(s_i)$, implement $d$ in $\bar{\mathcal B}$-dominant strategies.

## Proof sketch

Because $\hat L_i$ is linear in $m_{-i}$, every $b \in \bar B_{\theta_i}$ has $\int\hat L_i\,db$ $= \delta_i\sum_{j \neq i} b_{ij}\phi_{j|i}(\theta_i)$ $= \hat f_i(\theta_i)$, so $\bar B_{\theta_i} \subseteq B^{\hat\rho}_{\theta_i}$. Since $\delta_i > 0$, $b_{ij} > 0$ and each $\phi_{j|i}$ is nondecreasing, $\hat f_i$ is nondecreasing, so $W_i(m; \theta) - \hat f_i(m_i)$ is strictly decreasing in $m_i$ (the first term strictly, with slope $-\delta_i b_{ii}$). The cross condition holds as for independent types, and the lemma on neutralized strategic externalities, applied with $\mathcal B = \bar{\mathcal B}$, gives the result: for every conjecture in $C^{\bar{\mathcal B}}_{\theta_i}$ $\subseteq C^{\mathcal B^{\hat\rho}}_{\theta_i}$ the truth is the unique best reply.

## Depends on

- [Moment conditions and moment-condition transfers](moment-conditions-and-moment-condition-transfers.md)
- [A dominance condition for belief-free full implementation under public concavity](../belief-free-full-implementation-by-transfers/a-dominance-condition-for-belief-free-full-implementation-under-public-concavity.md)

## Proof depends on

- [Neutralized strategic externalities give dominant-strategy implementation](neutralized-strategic-externalities-give-dominant-strategy-implementation.md)

## Sources

- Mariann Ollár and Antonio Penta, "Full Implementation and Belief Restrictions", American Economic Review 107(8) (2017), 2243–2277, doi:10.1257/aer.20151462, Section IV.A, Proposition 6 and the discussion before it (pp. 2262–2263); Appendix, proof of Proposition 6.
