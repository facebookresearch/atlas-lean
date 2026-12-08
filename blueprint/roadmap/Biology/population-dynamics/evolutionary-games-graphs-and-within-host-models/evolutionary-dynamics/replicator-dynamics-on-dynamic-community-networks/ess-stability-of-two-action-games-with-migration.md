# ESS stability of two-action games with migration

This page studies replicator dynamics on a symmetric community network where the community densities change by migration, for two-action matrix games. It asks whether the evolutionarily stable states of the game keep their stability for the population state when individuals move between communities.

**Model.** A population game $(\mathcal Y, r)$ has a finite set of actions $\mathcal A$, population states $y$ in the simplex $\mathcal Y = \{y \in \mathbb R_+^{\mathcal A} : \mathbf 1^\top y = 1\}$ and positive rewards $r_i(y)$. Individuals live in communities $\mathcal H$ with densities $\eta_h$ ($\sum_h\eta_h = 1$). The number $x_{ih}$ is the fraction of the population that is in community $h$ and plays $i$, and the population state is $y = x\mathbf 1$. Encounters between communities $h$ and $k$ have strength $W_{hk}$, with $W$ nonnegative, irreducible and with positive diagonal. Migration from $h$ to $k$ occurs at rate $\lambda_{hk}\phi_{hk}(x)$, where $\lambda_{hk} \ge 0$ are constant movement tendencies and $\phi \ge 0$ is an environmental response. The co-evolution is

$$\dot\eta_h = \sum_k\lambda_{kh}\phi_{kh}(x)\eta_k - \eta_h\sum_k\lambda_{hk}\phi_{hk}(x),$$

$$\dot x_{ih} = \sum_k\lambda_{kh}\phi_{kh}(x)x_{ik} - x_{ih}\sum_k\lambda_{hk}\phi_{hk}(x) + \eta_h\sum_kx_{ik}W_{hk}r_i(y) - x_{ih}\sum_{j}\sum_kx_{jk}W_{hk}r_j(y),$$

a closed migration process coupled to a replicator equation on the community network.

$W$ is symmetric when $W = W^\top$. The game is a two-action matrix game when $\mathcal A$ has two actions and $r(y) = Ay$ with $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ and $a, b, c, d > 0$. A state $\hat y \in \mathcal Y$ is an evolutionarily stable state when there is $\delta > 0$ such that $\hat y \cdot Ay > y \cdot Ay$ for all $y \in \mathcal Y$ with $0 < \|y - \hat y\| < \delta$. The interior of the simplex is the set of $y \in \mathcal Y$ with $y_i > 0$ for every $i$, and an interior trajectory is one whose population state starts in it.

**Theorem.** If $W$ is symmetric and the game is a two-action matrix game, then an evolutionarily stable state $\hat y$ is locally asymptotically stable for the population state, and if $\hat y$ lies in the interior of the simplex, every interior trajectory converges to it.

## Proof sketch

For symmetric $W$ and matrix games the classical replicator Lyapunov function $P(y) = \prod_i y_i^{\hat y_i}$ still increases along the population state, giving the ESS results.

## Sources

- Alain Govaert, Lorenzo Zino and Emma Tegling, "Population Games on Dynamic Community Networks", *IEEE Control Systems Letters* 6 (2022), 2695–2700, <https://doi.org/10.1109/lcsys.2022.3174916>. Preprint version: arXiv:2203.00371 (2022), Theorem 2 (Section 3.B), <https://doi.org/10.48550/arXiv.2203.00371>.
