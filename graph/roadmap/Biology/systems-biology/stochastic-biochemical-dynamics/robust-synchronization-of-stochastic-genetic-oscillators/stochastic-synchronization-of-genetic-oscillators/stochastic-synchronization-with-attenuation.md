# Stochastic synchronization with attenuation

This page defines what it means for a network of coupled genetic oscillators driven by additive noise to synchronize stochastically. A level $\gamma$ measures how much of the noise energy can pass into the synchronization errors.

**Network.** Consider $N$ coupled oscillators $x_i \in \mathbb R^n$,

$$dx_i = \Big[F(x_i) + \sum_{j=1}^N G_{ij} D x_j\Big]dt + v_i(t)\,dw_i(t),\qquad i = 1,\dots,N, \tag{1}$$

where $F$ gives the dynamics of an individual oscillator. Here $D \in \mathbb R^{n\times n}$ is the inner coupling matrix. The coupling matrix $G$ has $G_{ij} \ge 0$ for $i \ne j$ and $G_{ii} = -\sum_{j\ne i} G_{ij}$. The noise intensities are $v_i \in L^2[0,\infty)$, and the $w_i$ are independent scalar Wiener processes. Let $U$ be a symmetric irreducible combination matrix with zero row sums and nonpositive off-diagonal entries. With $\mathbb E$ the expectation and $|\cdot|$ the Euclidean norm, put $\|z\|_{E_2}^2 = \mathbb E\int_0^\infty |z|^2\,dt$. Let $\|v_i\|_2^2 = \int_0^\infty |v_i|^2\,dt$ be the usual squared norm of $L^2[0,\infty)$.

**Definition.** For $\gamma > 0$, network (1) is stochastically synchronous with disturbance attenuation $\gamma$ if it synchronizes asymptotically when $v_i \equiv 0$, and, from identical initial conditions,

$$\sum_{i<j}(-U_{ij})\,\|x_i - x_j\|_{E_2}^2 < \gamma \sum_i \|v_i\|_2^2 \quad \text{for all nonzero } v. \tag{2}$$

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Mean-square synchronization is generally not achievable under persistent additive noise, which motivates the attenuation definition (Results, 'Theoretical results', before Definition 1; Appendix B).

## Sources

- C. Li, L. Chen, K. Aihara, "Stochastic synchronization of genetic oscillator networks", BMC Systems Biology 1:6 (2007), Eq. (1), Definition 1, Appendix B, <https://doi.org/10.1186/1752-0509-1-6>, PMCID PMC1839896.
