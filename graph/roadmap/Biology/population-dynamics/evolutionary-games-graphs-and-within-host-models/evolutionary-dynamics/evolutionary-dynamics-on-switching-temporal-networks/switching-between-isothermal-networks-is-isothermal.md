# Switching between isothermal networks is isothermal

**Setting.** $N$ individuals occupy the nodes of a network; residents have fitness $1$ and mutants fitness $r > 0$. Under *birth–death updating*, at each step an individual is chosen to reproduce with probability proportional to fitness and its offspring replaces a neighbour chosen with probability proportional to edge weight. In a *switching network* $(G_1, G_2, \tau)$ the contact network alternates between the static networks $G_1$ and $G_2$ on the same node set, every $\tau$ time steps (or at Markovian random times). Let $\rho$ be the fixation probability of a single mutant placed uniformly at random, and compare with the Moran (complete-graph) value

$$
\rho_{\mathrm{Moran}} = \frac{1 - 1/r}{1 - 1/r^{N}} .
$$

A network is an *amplifier* of selection if $\rho > \rho_{\mathrm{Moran}}$ for $r > 1$ and $\rho < \rho_{\mathrm{Moran}}$ for $r < 1$, a *suppressor* if the reverse holds, and *isothermal* if $\rho = \rho_{\mathrm{Moran}}$.

**Theorem.** If $G_1$ and $G_2$ are both isothermal (for undirected, possibly weighted networks: all nodes have equal weighted degree) and their union is connected, then for every $\tau\ge1$ the switching network $(G_1, G_2, \tau)$ is isothermal.

## Depends on

- [Moran Fixation](../../../isothermal-theorem-for-evolutionary-graph-dynami/moran-fixation.md)

## Proof depends on

- [Isothermal theorem, "if" direction](../../../isothermal-theorem-for-evolutionary-graph-dynami/average-fixation-eq-moran-fixation.md)

## Remarks

The source's claims beyond the statement above.

For small $N$ the fixation probability is computed exactly by solving the linear system for the Markov chain on (mutant set, network phase) states. In most cases switching networks are less amplifying than both constituent static networks, and most switching networks on at most six nodes are suppressors, although most static networks are amplifiers under birth–death updating with uniform initialization. (Abstract and Section 5 for switching networks being less amplifying and the six-node suppressor majority; Section 1 for static networks being mostly amplifiers; Section 3.2 for the computation; Section 4.1 and Tables 1 and 2 for the six-node counts.)

## Sources

- Jnanajyoti Bhaumik and Naoki Masuda, "Fixation probability in evolutionary dynamics on switching temporal networks", *Journal of Mathematical Biology* 87 (2023), 64, <https://doi.org/10.1007/s00285-023-01987-5>. Preprint version: arXiv:2304.00170 (2023), Theorem 2 and the definitions of amplifier, suppressor and isothermal networks, <https://doi.org/10.48550/arXiv.2304.00170>.
