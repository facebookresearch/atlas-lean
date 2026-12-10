# Parameter count of the scaled KFP model

This page counts the parameters of the kinetic flux profiling (KFP) model after it is scaled to proportions unlabeled, in turnover rates and flux ratios. It then compares this count with the minimum that flux balance allows.

**Graph model.** A pathway with $N$ metabolites and $R$ constant fluxes is a connected directed weighted graph whose edges split into labeled inputs $\mathcal E_{\mathcal L}$, unlabeled inputs $\mathcal E_{\mathcal U}$, outputs $\mathcal E_{\mathcal V}$ and internal edges $\mathcal E_{\mathcal W}$, every metabolite reachable from a labeled input. With $\mathbf W$ the weighted adjacency matrix of internal fluxes ($w_{ij}$ from $i$ to $j$), $\mathbf X^{\mathcal T}$ the diagonal matrix of total concentrations and $\hat{\mathbf b}$ the unlabeled inflows, the unlabeled concentrations $\mathbf X^{\mathcal U}$ after the switch to labeled nutrient at $t = 0$ satisfy the linear system

$$\dot{\mathbf X}^{\mathcal U} = \hat{\mathbf A}\mathbf X^{\mathcal U} + \hat{\mathbf b}, \qquad \mathbf X^{\mathcal U}(0) = \mathbf X^{\mathcal T}\mathbf 1,$$

where $\hat{\mathbf A} = (\mathbf W^{T} - \mathbf F_{\mathrm{out}})(\mathbf X^{\mathcal T})^{-1}$ collects $\mathbf W^{T}(\mathbf X^{\mathcal T})^{-1}$ minus the outflow terms, $\mathbf F_{\mathrm{in}}$ and $\mathbf F_{\mathrm{out}}$ are the diagonal matrices of total flux into and out of each metabolite, and $\mathbf 1$ is the all-ones vector. At metabolic steady state total inflow equals total outflow, $\mathbf F_{\mathrm{in}} = \mathbf F_{\mathrm{out}} = \mathbf F$ (diagonal). These flux-balance constraints reduce the original system to $R - N$ independent flux parameters.

**Scaled model.** In the measured proportions unlabeled $\bar{\mathbf X} = (\mathbf X^{\mathcal T})^{-1}\mathbf X^{\mathcal U}$, with flux-ratio parameters $\boldsymbol\alpha = \mathbf F^{-1}\hat{\mathbf b}$ ($\alpha_i$ is the fraction of flux into metabolite $i$ coming from unlabeled external input), $\mathbf B = \mathbf F^{-1}\mathbf W^{T}$ ($\beta_{ij}$ the fraction of flux into $i$ coming from $j$) and turnover rates $\mathbf K = (\mathbf X^{\mathcal T})^{-1}\mathbf F$,

$$\dot{\bar{\mathbf X}} = \mathbf K(\mathbf B - \mathbf I)\bar{\mathbf X} + \mathbf K\boldsymbol\alpha, \qquad \bar{\mathbf X}(0) = \mathbf 1,$$

where $\mathbf I$ is the $N \times N$ identity matrix.

**Counting.** The parameters of the scaled model are the non-zero entries of $\mathbf K$, $\boldsymbol\alpha$ and $\mathbf B$: one turnover rate per metabolite, one $\alpha_i$ per edge of $\mathcal E_{\mathcal U}$ and one $\beta_{ij}$ per edge of $\mathcal E_{\mathcal W}$. For each metabolite $i$ without a labeled input, one $\beta_{ij}$ is removed, because its fractions satisfy $\alpha_i + \sum_j \beta_{ij} = 1$. Here $|\mathcal E_{\mathcal V}|$ is the number of output edges, and every metabolite has an outflow when $|\mathcal E_{\mathcal V}| = N$.

**Theorem.** The scaled model has $R - |\mathcal E_{\mathcal V}|$ parameters ($N$ turnover rates plus flux ratios), which equals the minimum $R - N$ when every metabolite has an outflow.

## Sources

- B. Guppy, C. Mitchell and E. Taylor, "Parameter Estimation and Identifiability in Kinetic Flux Profiling Models of Metabolism", *Bulletin of Mathematical Biology* 87(1) (2024), 7, Section 2, parameter count of the scaled model after Theorem 1, <https://doi.org/10.1007/s11538-024-01386-x> (preprint arXiv:2407.08844).
