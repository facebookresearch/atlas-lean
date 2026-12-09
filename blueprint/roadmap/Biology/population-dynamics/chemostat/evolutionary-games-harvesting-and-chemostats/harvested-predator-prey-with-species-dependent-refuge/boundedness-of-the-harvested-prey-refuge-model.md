# Boundedness of the harvested prey-refuge model

This page concerns the long-term size of the populations in a harvested predator–prey model whose prey refuge grows with the number of predators. It asks whether solutions that start with both species present stay inside a region that does not depend on where they start.

**Model.** Prey $x$ and predators $y$ with logistic prey growth (rate $r$, carrying capacity $k$), a refuge that shelters the fraction $my$ of prey (so $(1 - my)x$ prey are exposed, for $my < 1$), Holling type II predation with attack rate $p$ and handling parameter $a$, conversion efficiency $e$, predator death rate $d$, catchabilities $q_1, q_2$ and harvesting efforts $E_1, E_2$:

$$\frac{dx}{dt} = rx\Big(1 - \frac{x}{k}\Big) - \frac{p(1 - my)xy}{1 + ax(1 - my)} - q_1E_1x, \qquad \frac{dy}{dt} = \frac{ep(1 - my)xy}{1 + ax(1 - my)} - dy - q_2E_2y.$$

The parameters $r, k, p, a, d, q_1, q_2$ are positive constants, $0 < e < 1$, and $E_1, E_2 \ge 0$. The positive quadrant is $\{(x, y) : x > 0,\ y > 0\}$. Solutions are uniformly bounded when one bound, independent of the initial state, eventually holds for every solution.

**Proposition.** All solutions starting in the positive quadrant are uniformly bounded.

## Depends on

None.

## Proof depends on

None.

## Expansion

Boundedness follows by combining the prey logistic bound with $e x + y$, whose derivative is bounded by a constant minus a multiple of itself.

## Sources

- Md. Manarul Haque, Sahabuddin Sarwardi, "Dynamics of a Harvested Prey–Predator Model with Prey Refuge Dependent on Both Species", International Journal of Bifurcation and Chaos 28 (2018), 1830040, <https://doi.org/10.1142/s0218127418300409>. Published version of arXiv:1703.09275, cited next; locators there refer to the arXiv version.
- Md. Manarul Haque, Sahabuddin Sarwardi, "Dynamics of a harvested prey-predator model with prey refuge depended on both species", arXiv (2017). Proposition 1 (Section 2.2, Boundedness). <https://doi.org/10.48550/arXiv.1703.09275>
