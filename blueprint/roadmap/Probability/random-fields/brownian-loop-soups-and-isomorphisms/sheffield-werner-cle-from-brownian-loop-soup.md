# Sheffield–Werner construction of $\mathrm{CLE}_\kappa$ from Brownian loop-soup clusters

A planar Brownian loop soup undergoes a clustering phase transition at intensity $\alpha = 1/2$ (central charge $c = 2\alpha = 1$): for $c > 1$ all loops merge into a single dense cluster, while for $c \in (0, 1]$ the outer boundaries of outermost clusters form the unique simple conformal loop ensemble $\mathrm{CLE}_\kappa$ with $c = (3\kappa - 8)(6 - \kappa)/(2\kappa)$ and $\kappa \in (8/3, 4]$.

Let $D \subsetneq \mathbb{C}$ be a proper simply connected planar domain, and for central charge $c > 0$ (equivalently intensity parameter $\alpha = c/2 > 0$) let $\mathcal{L}_D^{c/2}$ be the Brownian loop soup in $D$ with intensity $\frac{c}{2}\,\mu_D^{\mathrm{loop}}$. Two loops $\gamma, \gamma' \in \mathcal{L}_D^{c/2}$ belong to the same **cluster** if there is a finite chain of loops $\gamma = \gamma_0, \gamma_1, \dots, \gamma_m = \gamma'$ in $\mathcal{L}_D^{c/2}$ with $\gamma_{j-1} \cap \gamma_j \ne \emptyset$ for all $1 \le j \le m$.

1. **Clustering phase transition at $c = 1$ ($\alpha = 1/2$):**
   - If $c > 1$ ($\alpha > 1/2$), then almost surely $\mathcal{L}_D^{c/2}$ consists of a single cluster whose closure equals $\overline{D}$.
   - If $0 < c \le 1$ ($0 < \alpha \le 1/2$), then almost surely there are infinitely many clusters, no cluster touches $\partial D$, and every pair of distinct clusters has disjoint closures.

2. **Identification with $\mathrm{CLE}_\kappa$:** For every $c \in (0, 1]$, let $\Gamma_c$ denote the collection of outer boundaries of the outermost clusters of $\mathcal{L}_D^{c/2}$ (clusters not surrounded by any other cluster). Then $\Gamma_c$ is a simple conformal loop ensemble $\mathrm{CLE}_\kappa$ where $\kappa \in (8/3, 4]$ is the unique solution in $(8/3, 4]$ of

$$
c = \frac{(3\kappa - 8)(6 - \kappa)}{2\kappa}.
$$

In particular, $c = 1/2$ ($\alpha = 1/4$) corresponds to $\kappa = 3$, and the critical threshold $c = 1$ ($\alpha = 1/2$) corresponds to $\kappa = 4$.

3. **Uniqueness of simple CLEs:** Conversely, every simple conformal loop ensemble (satisfying non-triviality, conformal invariance, local finiteness, and conformal restriction) has the law of $\Gamma_c$ for a unique $c \in (0, 1]$, and each individual loop of $\mathrm{CLE}_\kappa$ is locally absolutely continuous with respect to $\mathrm{SLE}_\kappa$.

## Expansion

Break this characterization and loop-soup construction theorem into intermediate results:

1. **Sharpness of the clustering threshold $c = 1$:** Relate the probability that a loop-soup cluster disconnects an inner disk from $\partial D$ to a one-parameter family of radial conformal-restriction exponents, proving percolation into a single dense cluster for $c > 1$ and infinitely many separated clusters for $c \le 1$.
2. **Simplicity and disjointness of cluster outer boundaries:** Show that for $c \le 1$, the outer boundary of each outermost cluster is a Jordan curve disjoint from $\partial D$ and from all other cluster boundaries, and verify non-triviality and local finiteness.
3. **Conformal restriction of the cluster-boundary ensemble:** Derive the domain Markov property of $\Gamma_c$ from the Poisson restriction property of $\mathcal{L}_D^{c/2}$.
4. **Boundary-to-interior exploration and $\mathrm{SLE}_\kappa$ identification:** Construct the conformal-restriction exploration process discovering the loop surrounding a target point, identify its driving Lévy process via the chordal restriction classification, and match $c = (3\kappa - 8)(6 - \kappa)/(2\kappa)$ for $\kappa \in (8/3, 4]$.

## Depends on

- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)
- [Conformal invariance and restriction property of the Brownian loop measure](conformal-invariance-and-restriction-of-brownian-loop-measure.md)
- [Simple conformal loop ensemble ($\mathrm{CLE}_\kappa$)](conformal-loop-ensemble-definition.md)

## Proof depends on

- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)
- [Conformal invariance and restriction property of the Brownian loop measure](conformal-invariance-and-restriction-of-brownian-loop-measure.md)
- [Lawler–Schramm–Werner classification of chordal conformal restriction measures](chordal-conformal-restriction-measures.md)
- [Simple conformal loop ensemble ($\mathrm{CLE}_\kappa$)](conformal-loop-ensemble-definition.md)

## Sources

- S. Sheffield and W. Werner, *Conformal loop ensembles: the Markovian characterization and the loop-soup construction*, Ann. of Math. (2) 176 (2012), 1827–1917, [Annals of Mathematics](https://doi.org/10.4007/annals.2012.176.3.8), Theorem 1.5, Theorem 1.6, and Sections 8–9.
- T. Lupu, *Convergence of the two-dimensional random walk loop-soup clusters to CLE*, J. Eur. Math. Soc. (JEMS) 21 (2019), 1201–1227, [EMS Press](https://doi.org/10.4171/JEMS/859), Section 1.
