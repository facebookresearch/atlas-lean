# Optimal harvesting of the prey-refuge model

This page concerns how to choose harvesting efforts for both species of a predator–prey model with a prey refuge that depends on the predators, so that the present value of the net revenue stream is as large as possible. It asks what conditions interior optimal efforts satisfy at an optimal equilibrium.

**Model.** Prey $x$ and predators $y$ with logistic prey growth (rate $r$, carrying capacity $k$), a refuge that shelters the fraction $my$ of prey (so $(1 - my)x$ prey are exposed, for $my < 1$), Holling type II predation with attack rate $p$ and handling parameter $a$, conversion efficiency $e$, predator death rate $d$, catchabilities $q_1, q_2$ and harvesting efforts $E_1, E_2$:

$$\frac{dx}{dt} = rx\Big(1 - \frac{x}{k}\Big) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x, \qquad \frac{dy}{dt} = \frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y.$$

**Control problem.** Let $p_1, p_2$ be the prices per unit biomass of prey and predator, and let $c_1, c_2$ be the costs per unit effort. The net revenues are $\pi_x = (p_1q_1x - c_1)E_1$ and $\pi_y = (p_2q_2y - c_2)E_2$, and $\delta$ is the instantaneous annual rate of discount. The efforts $E_1(t), E_2(t)$ are controls with $0 \le E_i(t) \le (E_i)_{\max}$. They enter linearly in the Hamiltonian

$$H = e^{-\delta t}\big[(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2\big] + \lambda_1\Big[rx\Big(1 - \frac{x}{k}\Big) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x\Big] + \lambda_2\Big[\frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y\Big],$$

where $\lambda_1(t), \lambda_2(t)$ are the adjoint variables and $e^{\delta t}\lambda_1, e^{\delta t}\lambda_2$ are the shadow prices. Optimal efforts are singular (interior) when they do not lie on the bounds of the constraint, so that $\partial H/\partial E_1 = \partial H/\partial E_2 = 0$. The optimal steady state (optimal equilibrium) is a solution of the model under singular optimal efforts along which $x$, $y$, $E_1$ and $E_2$ are constant in time; in the formulas below $x$ and $y$ are its constant population levels. The user cost per unit effort is $e^{\delta t}\lambda_1q_1x$ for prey and $e^{\delta t}\lambda_2q_2y$ for predators. The marginal profit of effort is $\partial\pi_x/\partial E_1$ for prey and $\partial\pi_y/\partial E_2$ for predators.

**Theorem.** For the discounted revenue $\int_0^\infty e^{-\delta t}\,[(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2]\,dt$, at an optimal steady state, where $x$ and $y$ are constant, singular (interior) optimal efforts satisfy constant shadow prices $e^{\delta t}\lambda_1 = p_1 - c_1/(q_1x)$, $e^{\delta t}\lambda_2 = p_2 - c_2/(q_2y)$: the user cost per unit effort equals the discounted future marginal profit of effort at the optimal steady state.

## Depends on

None.

## Proof depends on

None.

## Expansion

The optimal-harvesting conditions are Pontryagin's maximum principle with controls entering linearly (singular arcs).

## Sources

- Md. Manarul Haque, Sahabuddin Sarwardi, "Dynamics of a Harvested Prey–Predator Model with Prey Refuge Dependent on Both Species", International Journal of Bifurcation and Chaos 28 (2018), 1830040, <https://doi.org/10.1142/s0218127418300409>. Published version of arXiv:1703.09275, cited next; locators there refer to the arXiv version.
- Md. Manarul Haque, Sahabuddin Sarwardi, "Dynamics of a harvested prey-predator model with prey refuge depended on both species", arXiv (2017). Section 7 (Optimal harvesting policy). <https://doi.org/10.48550/arXiv.1703.09275>
