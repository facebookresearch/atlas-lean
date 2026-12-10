# Dynamic state-density balance with migration

This page studies replicator dynamics on a community network where the community densities change by migration. It asks what a limit of the population state must be, and how the action frequencies in each community relate to that limit in the long run.

**Model.** A population game $(\mathcal Y, r)$ has a finite set of actions $\mathcal A$, population states $y$ in the simplex $\mathcal Y = \{y \in \mathbb R_+^{\mathcal A} : \mathbf 1^\top y = 1\}$ and positive rewards $r_i(y)$. Individuals live in communities $\mathcal H$ with densities $\eta_h$ ($\sum_h\eta_h = 1$). The number $x_{ih}$ is the fraction of the population that is in community $h$ and plays $i$. The system state $x$ is the matrix with entries $x_{ih}$, and $y = x\mathbf 1$. Encounters between communities $h$ and $k$ have strength $W_{hk}$, with $W$ nonnegative, irreducible and with positive diagonal. Migration from $h$ to $k$ occurs at rate $\lambda_{hk}\phi_{hk}(x)$, where $\lambda_{hk} \ge 0$ are constant movement tendencies and $\phi \ge 0$ is an environmental response. The co-evolution is

$$\dot\eta_h = \sum_k\lambda_{kh}\phi_{kh}(x)\eta_k - \eta_h\sum_k\lambda_{hk}\phi_{hk}(x),$$

$$\dot x_{ih} = \sum_k\lambda_{kh}\phi_{kh}(x)x_{ik} - x_{ih}\sum_k\lambda_{hk}\phi_{hk}(x) + \eta_h\sum_kx_{ik}W_{hk}r_i(y) - x_{ih}\sum_{j}\sum_kx_{jk}W_{hk}r_j(y),$$

a closed migration process coupled to a replicator equation on the community network. Here $x(t)$ and $\eta(t)$ are its solutions.

The support of $y$ is $\mathcal S_y = \{i \in \mathcal A : y_i > 0\}$. A state $y$ is a restricted Nash equilibrium when $r_i(y) = r_j(y)$ for all $i, j \in \mathcal S_y$. The density of community $h$ stays bounded away from zero when $\liminf_{t\to\infty}\eta_h(t) > 0$.

**Theorem.** If $x(t)\mathbf 1 \to y^*$, then $y^*$ is a restricted Nash equilibrium of the game, and in every community whose density stays bounded away from zero the local action frequencies converge to the global ones:
$$\lim_{t\to\infty}\frac{x_{ih}(t)}{\eta_h(t)} = y^*_i \quad\text{for all } i \in \mathcal A.$$
If moreover $\eta(t) \to \eta^*$, the system state converges to the rank-one matrix $y^*\eta^{*\top}$.

## Proof sketch

Because migration is action-independent, it moves all actions of a community in proportion, so it cannot by itself change the global action frequencies. Selection drives the population state, and mixing through the irreducible interaction matrix $W$ equalizes community compositions wherever communities remain occupied. At a limit point the replicator terms vanish only if every action in use earns the same reward, which is the restricted Nash condition.

## Sources

- Alain Govaert, Lorenzo Zino and Emma Tegling, "Population Games on Dynamic Community Networks", *IEEE Control Systems Letters* 6 (2022), 2695–2700, <https://doi.org/10.1109/lcsys.2022.3174916>. Preprint version: arXiv:2203.00371 (2022), Theorem 1 and Corollary 1.1 (Section 3.A), <https://doi.org/10.48550/arXiv.2203.00371>.
