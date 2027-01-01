# Kinetic crowd model with disease-state transitions

Let $\Omega \subseteq \mathbb R^2$ be a walking domain and $T \in \mathbb R$ (for $T \le 0$ the interval $(0, T)$ is empty and every distribution is a classical solution). Pedestrians have position $\mathbf x \in \Omega$, one of $N_\theta$ walking directions $\theta_i = 2\pi (i - 1)/N_\theta$, $i = 1, \dots, N_\theta$, and a disease state $\lambda_j$ in a finite set $I_\lambda$ (for instance $\{S, E, I, R\}$). A distribution $f_{ij}(t, \mathbf x)$ gives the number of pedestrians at $\mathbf x$ with direction $\theta_i$ and state $\lambda_j$ at time $t$, and the local density is

$$\rho(t, \mathbf x) = \sum_{j \in I_\lambda} \sum_{i=1}^{N_\theta} f_{ij}(t, \mathbf x).$$

The model's data are a speed $v[\rho](t, \mathbf x)$, which may depend on the whole density field $\rho$; rates $\mu$ and $\eta$ of interactions with the environment and with other walkers, functions of the local density; real turning weights $A_h(i)$ at each position, the source's probability that a walker with direction $\theta_h$ turns to $\theta_i$ because of the geometry (exit, walls); and real interaction weights $\mathcal B^{sr}_{hk}(i, j)[\rho]$ at each time and position, the source's probability that a walker in state $(\theta_h, \lambda_s)$ meeting one in state $(\theta_k, \lambda_r)$ moves to $(\theta_i, \lambda_j)$, which encode contagion. No sign or normalization of these weights is assumed. With $\mathbf v_i[\rho] = v[\rho]\,(\cos\theta_i, \sin\theta_i)$, the distribution $f$ is a *classical solution* of the model (Eqs. 1, 3) if, at every $t \in (0, T)$ and $\mathbf x \in \Omega$ and for all $i$ and $j$, the maps $s \mapsto f_{ij}(s, \mathbf x)$ and $\mathbf y \mapsto \mathbf v_i[\rho](t, \mathbf y)\, f_{ij}(t, \mathbf y)$ are differentiable at $t$ and at $\mathbf x$, and the balance equation

$$\partial_t f_{ij} + \mathrm{div}_{\mathbf x}\big(\mathbf v_i[\rho]\, f_{ij}\big) = \mu[\rho] \Big( \sum_{h=1}^{N_\theta} A_h(i)\, f_{hj} - f_{ij} \Big) + \eta[\rho] \Big( \sum_{s, r \in I_\lambda} \sum_{h, k = 1}^{N_\theta} \mathcal B^{sr}_{hk}(i, j)[\rho]\, f_{hs} f_{kr} - f_{ij}\, \rho \Big)$$

holds there. Boundary conditions at walls and exits are not part of this definition.

## Remarks

Further results have pages of their own: the [compartment totals](compartment-total.md) $S(t) = \int_\Omega \sum_i f_{iS}(t, \mathbf x)\, d\mathbf x, \ldots$ and the [population](population.md) they sum to when every class density is integrable on $\Omega$; the [normalization](is-normalized.md) (Eq. 2) $\sum_i A_h(i) = 1$ and $\sum_{j}\sum_i \mathcal B^{sr}_{hk}(i, j) = 1$, under which the [interaction terms sum to zero](sum-interaction-eq-zero.md) and a classical solution satisfies the [continuity equation](continuity-equation.md) $\partial_t \rho + \mathrm{div}_{\mathbf x} \sum_{i,j} \mathbf v_i f_{ij} = 0$, so that, on a compact $\Omega$ with $C^1$ density and under the integrated-divergence and flux identity stated there, [pedestrians enter and leave only through the boundary](has-deriv-at-population.md); and the [product kernel](product-kernel.md) $\mathcal B^{sr}_{hk}(i, j) = \mathcal B^1_{hk}(i)\, \mathcal B^2_{sr}(j)$ with its [normalization](is-normalized-of-kernel-eq-product-kerne.md).

## Expansion

Under the normalization in Remarks, summing the first bracket over $i$ and $j$ gives $\sum_{h,j} f_{hj} - \rho = 0$, and summing the second gives $\sum_{h,k,s,r} f_{hs} f_{kr} - \rho^2 = \rho^2 - \rho^2 = 0$. Summing $f_{ij}$ over directions gives the respective class densities. The four-state example $\{S, E, I, R\}$ with an [SEIR-type](../../sir-seir-and-sis-models/seir-epidemic-model/README.md) contagion law requires a separate choice of class set, rates and transition kernel.

## Sources

- J. P. Agnelli, B. Buffa, D. A. Knopoff, et al., *A spatial kinetic model of crowd evacuation dynamics with infectious disease contagion*, Bull. Math. Biol. (2023). <https://doi.org/10.1007/s11538-023-01127-6> (PMCID: PMC9937870), Section 2.2, Eqs. (1)–(3) and Remarks 4–5
