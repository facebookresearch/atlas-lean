# Bionomic equilibria of the prey-refuge model

This page concerns the economics of harvesting both species of a predator–prey model with a prey refuge that depends on the predators. It asks at which population levels the biological equilibrium and the economic equilibrium of each fishery hold together, and when a fishery shuts down.

**Model.** Prey $x$ and predators $y$ with logistic prey growth (rate $r$, carrying capacity $k$), a refuge that shelters the fraction $my$ of prey (so $(1 - my)x$ prey are exposed, for $my < 1$), Holling type II predation with attack rate $p$ and handling parameter $a$, conversion efficiency $e$, predator death rate $d$, catchabilities $q_1, q_2$ and harvesting efforts $E_1, E_2 \ge 0$:

$$\frac{dx}{dt} = rx\Big(1 - \frac{x}{k}\Big) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x, \qquad \frac{dy}{dt} = \frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y.$$

**Revenue.** Let $p_1, p_2$ be the prices per unit biomass of prey and predator, and let $c_1, c_2$ be the costs per unit effort of harvesting them. The net revenue is $(p_1q_1x - c_1)E_1 + (p_2q_2y - c_2)E_2$, the sum of the prey fishery's net revenue $\pi_x = (p_1q_1x - c_1)E_1$ and the predator fishery's net revenue $\pi_y = (p_2q_2y - c_2)E_2$. The prey fishery's revenue per unit effort is $p_1q_1x$ and the predator fishery's is $p_2q_2y$; a fishery's cost exceeds its revenue when $c_1 > p_1q_1x$ (prey) or $c_2 > p_2q_2y$ (predator). A fishery is operating when its effort is positive and closed when its effort is $0$.

**Bionomic equilibrium.** A bionomic equilibrium $(x_\infty, y_\infty, E_1^\infty, E_2^\infty)$, with $x_\infty, y_\infty > 0$, is a point where the biological equilibrium (both right-hand sides of the model vanish) and the economic equilibrium hold together. The economic equilibrium is taken fishery by fishery (open access): each fishery earns zero net revenue, $(p_1q_1x_\infty - c_1)E_1^\infty = 0$ and $(p_2q_2y_\infty - c_2)E_2^\infty = 0$.

**Proposition.** With prices $p_1, p_2$ and costs per unit effort $c_1, c_2$ as above, at a bionomic equilibrium with both fisheries operating, $x_\infty = c_1/(p_1q_1)$ and $y_\infty = c_2/(p_2q_2)$, and a fishery closes when its cost exceeds its revenue at the biological equilibrium.

## Depends on

None.

## Proof depends on

None.

## Sources

- Md. Manarul Haque, Sahabuddin Sarwardi, "Dynamics of a Harvested Prey–Predator Model with Prey Refuge Dependent on Both Species", International Journal of Bifurcation and Chaos 28 (2018), 1830040, <https://doi.org/10.1142/s0218127418300409>. Published version of arXiv:1703.09275, cited next; locators there refer to the arXiv version.
- Md. Manarul Haque, Sahabuddin Sarwardi, "Dynamics of a harvested prey-predator model with prey refuge depended on both species", arXiv (2017). Section 6 (Bionomic equilibrium, Cases I–IV). <https://doi.org/10.48550/arXiv.1703.09275>
