# Robust implementation by iterated deletion of never-best responses

In an [aggregator environment](aggregator-environments-with-strict-single-crossing.md), a *mechanism* $\mathcal M = (M_1, \dots, M_I, g)$ has compact message sets $M_i$ and an outcome function $g : M \to Y$; in the *direct mechanism* $M_i = \Theta_i$ and $g = f$. Let $S^0_i(\theta_i) = M_i$ and, for $k \ge 0$, let $S^{k+1}_i(\theta_i)$ be the set of $m_i \in M_i$ for which there is a Borel probability measure $\lambda_i$ on $M_{-i} \times \Theta_{-i}$, giving probability one to pairs $(m_{-i}, \theta_{-i})$ with $m_j \in S^k_j(\theta_j)$ for all $j \neq i$, under which $m_i$ maximizes $\int u_i(g(m'_i, m_{-i}), (\theta_i, \theta_{-i}))\,d\lambda_i$ over $m'_i \in M_i$. Let $S^{\mathcal M}_i(\theta_i) = \bigcap_{k \ge 0} S^k_i(\theta_i)$.

The social choice function $f$ is *robustly implemented* by $\mathcal M$ if $m \in S^{\mathcal M}(\theta)$ implies $g(m) = f(\theta)$, for every $\theta$. A *report profile* is $\beta = (\beta_1, \dots, \beta_I)$ with $\beta_i(\theta_i) \subseteq \Theta_i$ and $\theta_i \in \beta_i(\theta_i)$ for all $i$ and $\theta_i$; the truthful report profile $\beta^*$ has $\beta^*_i(\theta_i) = \{\theta_i\}$.

## Depends on

- [Aggregator environments with strict single crossing](aggregator-environments-with-strict-single-crossing.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Section 2, the iterative definition and Definition 1 (p. 1179).
