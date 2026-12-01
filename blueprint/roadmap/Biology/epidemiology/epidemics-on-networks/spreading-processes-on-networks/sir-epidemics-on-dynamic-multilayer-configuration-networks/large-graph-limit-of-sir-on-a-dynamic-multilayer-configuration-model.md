# Large-graph limit of SIR epidemics on a dynamic multilayer configuration model

**Model.** A random multilayer configuration model $\mathcal{G}_r(\psi, n)$ on $n$ nodes has $r$ layers of edges, each layer standing for a mode of transmission. Each node draws a degree vector $\mathbf{k} = (k_1,\dots,k_r)$ from a distribution $(p_{\mathbf{k}})$ with probability generating function $\psi(\mathbf{x}) = \sum_{\mathbf{k}} p_{\mathbf{k}} \mathbf{x}^{\mathbf{k}}$, and half-edges are paired uniformly within each layer. A Markovian SIR epidemic runs on the graph: infection crosses an active layer-$j$ edge from $I$ to $S$ at rate $\beta_j$ and infected nodes recover at rate $\gamma$. The network responds to the epidemic: an infected node deactivates (drops) its active layer-$j$ edges to susceptible nodes at rate $\delta_j$, or activates its inactive layer-$j$ edges to susceptible nodes at rate $\eta_j$. Each layer is either deactivating or activating, not both: layers $1,\dots,m$ are deactivating ($\eta_j = 0$) and all their edges start active, and layers $m+1,\dots,r$ are activating ($\delta_j = 0$) and all their edges start inactive. This is the setting of the source's Theorem 3.1 ("We assume that a layer cannot be both activating and deactivating, i.e. at most one of $\delta_j$ and $\eta_j$ are nonzero"); the theorem does not cover layers with both rates positive. Write $\mu_j = \partial_j\psi(\mathbf 1)$ for the mean layer-$j$ degree.

**Assumptions.** (A1) On $(0,T]$ the number of susceptible half-edges tends to infinity with high probability. (A2) The initial fractions of $S$, $I$, $R$ nodes converge in probability to $\alpha^S, \alpha^I, \alpha^R$ with $\alpha^S, \alpha^I > 0$, the initially infected and recovered nodes being chosen at random. (A3) $\sum_{\mathbf{k}} \|\mathbf{k}\|^2 p_{\mathbf{k}} < \infty$.

**Theorem (strong law of large numbers).** Let $\mathbf{X}(t) = \big(X^S, X^I, (X^{SI}_j)_j, (X^{\widetilde{SI}}_j)_j, (X^{SS}_j)_j, (X^{\widetilde{SS}}_j)_j\big)(t)$ count susceptible and infected nodes and, per layer, active and inactive susceptible-infected and susceptible-susceptible dyads, let $X^{S\bullet}_j(t)$ be the number of layer-$j$ half-edges (active or inactive) of susceptible nodes, and let $\boldsymbol\Theta(t)$ have components $\Theta_j(t) = \exp\big(-\beta_j\int_0^t X^{SI}_j(s)/X^{S\bullet}_j(s)\,ds\big)$, the probability that a layer-$j$ half-edge of a susceptible node has not transmitted infection by time $t$ (the source's (6)). Under (A1)–(A3), for every $0 < T < \infty$,

$$
\sup_{0 < t \le T} \big\| (\mathbf{X}/n, \boldsymbol\Theta)(t) - (\mathbf{x}, \boldsymbol\theta)(t) \big\| \xrightarrow{P} 0,
$$

where $\mathbf{x} = \big(S, I, ([SI]_j)_j, ([\widetilde{SI}]_j)_j, ([SS]_j)_j, ([\widetilde{SS}]_j)_j\big)$ and $\boldsymbol\theta$ solve, for $j = 1,\dots,r$ (the source's (11)-(12)),

$$
\begin{aligned}
\frac{dS}{dt} &= -\sum_{l=1}^r \beta_l [SI]_l, \qquad \frac{dI}{dt} = \sum_{l=1}^r \beta_l [SI]_l - \gamma I,\\
\frac{d[SI]_j}{dt} &= \sum_{l=1}^r \beta_l \bar\kappa_{jl}(\boldsymbol\theta)\frac{[SI]_l}{S}\big([SS]_j - [SI]_j\big) - (\beta_j + \gamma + \delta_j)[SI]_j + \eta_j[\widetilde{SI}]_j,\\
\frac{d[\widetilde{SI}]_j}{dt} &= \sum_{l=1}^r \beta_l \bar\kappa_{jl}(\boldsymbol\theta)\frac{[SI]_l}{S}\big([\widetilde{SS}]_j - [\widetilde{SI}]_j\big) - (\gamma + \eta_j)[\widetilde{SI}]_j + \delta_j[SI]_j,\\
\frac{d[SS]_j}{dt} &= -2\sum_{l=1}^r \beta_l \bar\kappa_{jl}(\boldsymbol\theta)\frac{[SI]_l[SS]_j}{S}, \qquad \frac{d[\widetilde{SS}]_j}{dt} = -2\sum_{l=1}^r \beta_l \bar\kappa_{jl}(\boldsymbol\theta)\frac{[SI]_l[\widetilde{SS}]_j}{S},\\
\frac{d\theta_j}{dt} &= -\beta_j\frac{[SI]_j}{\alpha^S\,\partial_j\psi(\boldsymbol\theta)},
\end{aligned}
$$

with $\bar\kappa_{jl}(\mathbf{x}) = \dfrac{\psi(\mathbf{x})\,\partial^2_{jl}\psi(\mathbf{x})}{\partial_j\psi(\mathbf{x})\,\partial_l\psi(\mathbf{x})}$ (the source's (10)), $\boldsymbol\theta(0) = \mathbf{1}$, and $\mathbf{x}(0) = \boldsymbol\alpha$, where $S(0) = \alpha^S$, $I(0) = \alpha^I$ and, for the deactivating layers $j \le m$, $[SI]_j(0) = \alpha^S\alpha^I\mu_j$, $[SS]_j(0) = (\alpha^S)^2\mu_j$, $[\widetilde{SI}]_j(0) = [\widetilde{SS}]_j(0) = 0$, while for the activating layers $j > m$ the active and inactive values are exchanged. The source's (11) prints the infected component as $\mathcal{H}^I(I,[\mathbf{SI}]) = \sum_{j=1}^r(\beta_r[SI]_r) - \gamma I$; the summand $\beta_j[SI]_j$ used here is the one its $\mathcal{H}^S$ and its pairwise system (16) carry. Along the solution, $S(t) = \alpha^S\psi(\boldsymbol\theta(t))$, since $\frac{d}{dt}\big(\alpha^S\psi(\boldsymbol\theta)\big) = \alpha^S\sum_j \partial_j\psi(\boldsymbol\theta)\,\theta_j' = -\sum_j\beta_j[SI]_j$ and $\alpha^S\psi(\mathbf 1) = \alpha^S$.

**Corollaries.**

1. For a static network ($\delta_j = \eta_j = 0$) whose edges are all active ($m = r$; a static layer whose edges all start inactive never transmits, and its $\theta_j$ stays $1$), the limit is the edge-based model with multiple modes of transmission:

$$
\frac{d\theta_j}{dt} = -\beta_j \theta_j + \beta_j \alpha^S \frac{\partial_j \psi(\boldsymbol\theta)}{\partial_j \psi(\mathbf{1})} + \gamma (1 - \theta_j) + \beta_j \alpha^R, \qquad \frac{dR}{dt} = \gamma I,
$$

with $S = \alpha^S \psi(\boldsymbol\theta)$ and $I = 1 - S - R$. For $r = 1$ this is the Volz–Miller edge-based SIR model.
2. Call the degree distribution of **multivariate Poisson type** if $\bar\kappa_{ij}(\mathbf{x}) = \bar\kappa_{ij}(\mathbf 1) =: \kappa_{ij}$ for all $\mathbf x$ and all $i, j$ (the source's (14)). The name is a label, not the Poisson law: in a single layer the condition reads $\psi'(x) = \psi'(1)\psi(x)^\kappa$, which the Poisson ($\kappa = 1$), binomial ($\kappa < 1$, including $k$-regular graphs) and negative binomial ($\kappa > 1$, including geometric) laws satisfy, and with independent layers it holds exactly when every layer's degree law is of this type. The limit $(\mathbf{x},\boldsymbol\theta)$ of the theorem solves the **pairwise model**, the system above for $\mathbf x$ with every $\bar\kappa_{jl}(\boldsymbol\theta)$ replaced by the constant $\kappa_{jl}$ (the source's (16), with initial condition $\boldsymbol\alpha$ as in its (17)), if and only if the degree distribution is of multivariate Poisson type. For a static single layer ($r = 1$, $\delta_1 = \eta_1 = 0$) the pairwise model is Rand's correlation equations (the source's (18))

$$
\frac{dS}{dt} = -\beta[SI], \qquad \frac{dI}{dt} = \beta[SI] - \gamma I, \qquad \frac{d[SI]}{dt} = \beta\kappa\frac{[SS][SI]}{S} - \beta\kappa\frac{[SI]^2}{S} - (\beta + \gamma)[SI], \qquad \frac{d[SS]}{dt} = -2\beta\kappa\frac{[SS][SI]}{S},
$$

and the limit solves them exactly when the degree distribution is of univariate Poisson type.

## Depends on

- [Kenah–Robins epidemic percolation networks](../../epidemics-on-random-graphs/kenah-robins-epidemic-percolation-network-exact-isomorphism-of-network.md)

## Expansion

The proof follows a susceptible node's half-edges rather than the whole graph. The quantity $\Theta_j(t)$, with limit $\theta_j(t)$, is the probability that a layer-$j$ half-edge of a susceptible node has not transmitted infection by time $t$, so a node with degree vector $\mathbf{k}$ is still susceptible with probability close to $\boldsymbol\theta^{\mathbf{k}}$. Its scaled susceptible count therefore concentrates on $\alpha^S p_{\mathbf{k}} \boldsymbol\theta^{\mathbf{k}}$, and the susceptible half-edge count on $\alpha^S \boldsymbol\theta \cdot \nabla\psi(\boldsymbol\theta)$. The dyad counts are semimartingales whose compensators are, up to vanishing error terms, functions of these quantities. Kurtz-type convergence of density-dependent jump processes, combined with the configuration-model pairing, closes the system. For Poisson-type degree distributions the excess-degree factors become constants $\kappa_{ij}$, which makes the pair approximation exact.

## Sources

- Karly A. Jacobsen, Mark G. Burch, Joseph H. Tien, Grzegorz A. Rempała, "The large graph limit of a stochastic epidemic model on a dynamic multilayer network", Journal of Biological Dynamics 12 (2018), 746–788, <https://doi.org/10.1080/17513758.2018.1515993>. Published version of arXiv:1605.02809, cited next; locators there refer to the arXiv version.
- Karly A. Jacobsen, Mark G. Burch, Joseph H. Tien, Grzegorz A. Rempała, "The large graph limit of a stochastic epidemic model on a dynamic multilayer network", arXiv (2016). Theorem 3.1, Corollary 3.2, Corollary 3.3, Corollary 3.4, Corollary 3.5, Lemma B.1, Lemma B.2. <https://doi.org/10.48550/arXiv.1605.02809>
