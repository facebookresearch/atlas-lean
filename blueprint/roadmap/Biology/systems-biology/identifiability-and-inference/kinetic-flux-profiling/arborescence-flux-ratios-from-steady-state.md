# Arborescence flux ratios from steady state

This page asks when the flux ratios of a scaled kinetic flux profiling (KFP) model can be found from the steady-state proportions unlabeled alone. It treats a pathway shaped as an arborescence, which is a tree rooted at the labeled input.

**Graph model.** A pathway with $N$ metabolites and $R$ constant fluxes is a connected directed weighted graph whose edges split into labeled inputs $\mathcal E_{\mathcal L}$, unlabeled inputs $\mathcal E_{\mathcal U}$, outputs $\mathcal E_{\mathcal V}$ and internal edges $\mathcal E_{\mathcal W}$, every metabolite reachable from a labeled input. With $\mathbf W$ the weighted adjacency matrix of internal fluxes ($w_{ij}$ from $i$ to $j$), $\mathbf X^{\mathcal T}$ the diagonal matrix of total concentrations and $\hat{\mathbf b}$ the unlabeled inflows, the unlabeled concentrations $\mathbf X^{\mathcal U}$ after the switch to labeled nutrient at $t = 0$ satisfy the linear system

$$\dot{\mathbf X}^{\mathcal U} = \hat{\mathbf A}\mathbf X^{\mathcal U} + \hat{\mathbf b}, \qquad \mathbf X^{\mathcal U}(0) = \mathbf X^{\mathcal T}\mathbf 1,$$

where $\hat{\mathbf A} = (\mathbf W^{T} - \mathbf F_{\mathrm{out}})(\mathbf X^{\mathcal T})^{-1}$ collects $\mathbf W^{T}(\mathbf X^{\mathcal T})^{-1}$ minus the outflow terms, $\mathbf F_{\mathrm{in}}$ and $\mathbf F_{\mathrm{out}}$ are the diagonal matrices of total flux into and out of each metabolite, and $\mathbf 1$ is the all-ones vector. At metabolic steady state total inflow equals total outflow, $\mathbf F_{\mathrm{in}} = \mathbf F_{\mathrm{out}} = \mathbf F$ (diagonal).

**Scaled model.** In the measured proportions unlabeled $\bar{\mathbf X} = (\mathbf X^{\mathcal T})^{-1}\mathbf X^{\mathcal U}$, with flux-ratio parameters $\boldsymbol\alpha = \mathbf F^{-1}\hat{\mathbf b}$ ($\alpha_i$ is the fraction of flux into metabolite $i$ coming from unlabeled external input), $\mathbf B = \mathbf F^{-1}\mathbf W^{T}$ ($\beta_{ij}$ the fraction of flux into $i$ coming from $j$) and turnover rates $\mathbf K = (\mathbf X^{\mathcal T})^{-1}\mathbf F$,

$$\dot{\bar{\mathbf X}} = \mathbf K(\mathbf B - \mathbf I)\bar{\mathbf X} + \mathbf K\boldsymbol\alpha, \qquad \bar{\mathbf X}(0) = \mathbf 1,$$

where $\mathbf I$ is the $N \times N$ identity matrix. Its unique steady state is $\bar{\mathbf X}^{ss} = (\mathbf I - \mathbf B)^{-1}\boldsymbol\alpha$, with entries $\bar x_i^{ss}$. Flux ratios are recoverable from steady state when the map $(\boldsymbol\alpha, \mathbf B) \mapsto \bar{\mathbf X}^{ss}$ is injective.

**Arborescence.** The pathway is an arborescence when it has one labeled input, at a metabolite called the root, and exactly one directed walk of internal edges from the root to each metabolite. Each non-root metabolite (node) $i$ then has a unique upstream metabolite $j$, the origin of its only internal inflow.

**Theorem.** Flux ratios are recoverable from steady state only when the map $(\boldsymbol\alpha, \mathbf B) \mapsto \bar{\mathbf X}^{ss}$ is injective; for an arborescence (tree-shaped pathway) it is, since each non-root node satisfies $\bar x_i^{ss} = 1 - (1 - \alpha_i)(1 - \bar x_j^{ss})$ with $j$ its unique upstream metabolite.

## Expansion

A reversible two-metabolite example has three flux ratios but only two steady-state observations, so transient data are needed; Bayesian estimation on simulated time courses quantifies how many time points suffice.

## Sources

- B. Guppy, C. Mitchell and E. Taylor, "Parameter Estimation and Identifiability in Kinetic Flux Profiling Models of Metabolism", *Bulletin of Mathematical Biology* 87(1) (2024), 7, Section 3.1, arborescence case after the necessary condition, <https://doi.org/10.1007/s11538-024-01386-x> (preprint arXiv:2407.08844).
