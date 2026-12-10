# Linearized RHS

For $N$ species with diffusion rates $D_i$, interaction coefficients $\gamma_{ij}$, a kernel $K$
and constant densities $\rho = (\rho_1, \ldots, \rho_N)$, the linear operator sending complex-valued
$v = (v_1, \ldots, v_N)$ to $D_i \Delta v_i + \rho_i \sum_j \gamma_{ij} \Delta (K * v_j)$ in each
component $i$, where $K * v_j$ is the convolution over one period box.
