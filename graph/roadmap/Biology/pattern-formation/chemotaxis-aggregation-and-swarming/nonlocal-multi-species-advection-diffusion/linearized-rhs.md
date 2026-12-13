# Linearized RHS

For $N$ species with diffusion rates $D_i$, interaction coefficients $\gamma_{ij}$, a kernel $K$
and constant densities $\rho = (\rho_1, \ldots, \rho_N)$, the map sending complex-valued
$v = (v_1, \ldots, v_N)$ to $D_i \Delta v_i + \rho_i \sum_j \gamma_{ij} \Delta (K * v_j)$ in each
component $i$, where $K * v_j$ is the convolution over the period box
$[0, L_1] \times \cdots \times [0, L_n]$ with side lengths $L = (L_1, \ldots, L_n)$.
