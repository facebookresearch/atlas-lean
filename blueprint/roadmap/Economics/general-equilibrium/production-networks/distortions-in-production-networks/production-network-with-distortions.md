# Production network with distortions

An economy has $N$ sectors $i \in I$ and a representative household with preferences $U(C) - V(L)$, where $U, V$ are twice continuously differentiable with $U' > 0$, $U'' < 0$, $V' > 0$, $V'' > 0$ and the Inada conditions.

- *Firms.* Sector $i$ has a unit mass of monopolistically competitive firms $k$, producing $y_{i,k} = z_iF_i(\ell_{i,k}, G_i(\mathbf x_{i,k}))$ from labor and the sectoral goods $\mathbf x_{i,k} = (x_{i1,k}, \dots, x_{iN,k})$. Their outputs are aggregated by a competitive producer with a CES of elasticity $\theta_i > 1$, so that the distortion $\varphi_i$ below is positive. Each firm pays a revenue tax $\tau_i$.
- *Technologies.* $F_i$, $G_i$ and the consumption aggregator $C(c_1, \dots, c_N)$ are neoclassical: homogeneous of degree one, twice continuously differentiable, with positive and diminishing marginal products, and zero at zero.
- *Wasted rents.* A fraction $1 - \delta_i \in (0, 1]$ of sector $i$'s tax revenue is rebated to the household lump sum, and the rest, $h_i = \delta_i\tau_i y_i$ units of good $i$, is discarded.
- *Clearing.* Markets clear: $y_i = c_i + h_i + \sum_j x_{ji}$ and $L = \sum_i \ell_i$. The final good $C$ is the numeraire.

An *equilibrium* in a state $s = (z, \tau, \theta, \delta)$ is an allocation and prices such that firms maximize profits, the household optimizes subject to its budget, and markets clear.

The *reduced-form distortion* and *wasted distortion* of sector $i$ are

$$\varphi_i = \frac{\theta_i - 1}{\theta_i}\,\frac{1 - \tau_i}{1 - \delta_i\tau_i}, \qquad \psi_i = 1 - \delta_i\tau_i,$$

and *net output* is $q_i = \psi_i y_i$. Write $a_i = \psi_i z_i$ for effective productivity.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Bigio and J. La'O, "Distortions in production networks", *The Quarterly Journal of Economics* 135(4):2187–2253, 2020, <https://doi.org/10.1093/qje/qjaa018>: Sections 2 (environment) and 3 (Definition 1 and equation (7)). Locators are to the working paper of April 22, 2020, whose text was read, with page numbers as printed; the published numbering was not checked. Pages 6–9.
