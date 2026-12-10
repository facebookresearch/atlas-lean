# Flux balance leaves R − N independent fluxes

This page counts the independent flux parameters of a kinetic flux profiling (KFP) model of a metabolic pathway at metabolic steady state, where total inflow equals total outflow at every metabolite. The count is for the original model in concentrations, before it is scaled to proportions unlabeled.

**Graph model.** A pathway with $N$ metabolites and $R$ constant fluxes is a connected directed weighted graph whose edges split into labeled inputs $\mathcal E_{\mathcal L}$, unlabeled inputs $\mathcal E_{\mathcal U}$, outputs $\mathcal E_{\mathcal V}$ and internal edges $\mathcal E_{\mathcal W}$, every metabolite reachable from a labeled input. With $\mathbf W$ the weighted adjacency matrix of internal fluxes ($w_{ij}$ from $i$ to $j$), $\mathbf X^{\mathcal T}$ the diagonal matrix of total concentrations and $\hat{\mathbf b}$ the unlabeled inflows, the unlabeled concentrations $\mathbf X^{\mathcal U}$ after the switch to labeled nutrient at $t = 0$ satisfy the linear system (the original system)

$$\dot{\mathbf X}^{\mathcal U} = \hat{\mathbf A}\mathbf X^{\mathcal U} + \hat{\mathbf b}, \qquad \mathbf X^{\mathcal U}(0) = \mathbf X^{\mathcal T}\mathbf 1,$$

where $\hat{\mathbf A} = (\mathbf W^{T} - \mathbf F_{\mathrm{out}})(\mathbf X^{\mathcal T})^{-1}$ collects $\mathbf W^{T}(\mathbf X^{\mathcal T})^{-1}$ minus the outflow terms, $\mathbf F_{\mathrm{in}}$ and $\mathbf F_{\mathrm{out}}$ are the diagonal matrices of total flux into and out of each metabolite, and $\mathbf 1$ is the all-ones vector. The parameters of this system are the fluxes $f_1, \dots, f_R$, one per edge.

**Flux-balance constraints.** At metabolic steady state total inflow equals total outflow, $\mathbf F_{\mathrm{in}} = \mathbf F_{\mathrm{out}} = \mathbf F$ (diagonal). Equivalently, $\mathbf M\mathbf f = 0$, where $\mathbf f = (f_1, \dots, f_R)$ and $\mathbf M$ is the $N \times R$ incidence matrix whose entry $m_{ij}$ is $1$ if flux $j$ enters metabolite $i$, $-1$ if flux $j$ leaves metabolite $i$, and $0$ otherwise.

**Theorem.** The flux-balance constraints allow the original system to be rewritten in terms of $R - N$ independent flux parameters.

## Sources

- B. Guppy, C. Mitchell and E. Taylor, "Parameter Estimation and Identifiability in Kinetic Flux Profiling Models of Metabolism", *Bulletin of Mathematical Biology* 87(1) (2024), 7, Theorem 1 (Section 2), <https://doi.org/10.1007/s11538-024-01386-x> (preprint arXiv:2407.08844).
