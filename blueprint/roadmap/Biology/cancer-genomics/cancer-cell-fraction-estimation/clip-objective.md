# Clip Objective

For $N$ variants with depths $n_i>0$ and counts $0\le r_i\le n_i$, write $\theta_i$ for
`expectedVAF` at real $\rho$ and logit $\omega_i$. For any penalty $p:\mathbb R\to\mathbb R$,

$$F(\omega)=\frac12\sum_i\frac{n_i(\theta_i-r_i/n_i)^2}{\theta_i(1-\theta_i)}
  +\sum_{i\le j}p(|\omega_i-\omega_j|).$$

The sum includes each diagonal term $p(0)$; these vanish for lasso, MCP and SCAD, not for
arbitrary $p$. The formula uses total real division; `IsClipFit` restricts the fit to interior
fractions.

## Sources

- S. C. Dentro et al., “Characterizing genetic intra-tumor heterogeneity across 2,658 human cancer genomes”, STAR Methods, “CliP”, displayed penalized profile likelihood (<https://doi.org/10.1016/j.cell.2021.03.009>).
