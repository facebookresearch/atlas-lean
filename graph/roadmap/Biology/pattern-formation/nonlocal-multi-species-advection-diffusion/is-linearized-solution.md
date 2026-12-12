# Is Linearized Solution

For $N$ species with diffusion rates $D_i$, constant densities $\rho_i$, interaction
coefficients $\gamma_{ij}$, a kernel $K$ and side lengths $L_1, \ldots, L_n$: a function
$v(t, x) = (v_1, \ldots, v_N)$, defined for every real time $t$ (negative times included), such that
for each $t$ every $v_i(t, \cdot)$ is $C^2$ and periodic for the lattice
$L_1\mathbb{Z} \times \cdots \times L_n\mathbb{Z}$, and $\partial_t v_i(t, x) = D_i \Delta v_i(t,
x) + \rho_i \sum_j \gamma_{ij} \Delta (K * v_j(t, \cdot))(x)$ for every $t$, $x$ and $i$.
