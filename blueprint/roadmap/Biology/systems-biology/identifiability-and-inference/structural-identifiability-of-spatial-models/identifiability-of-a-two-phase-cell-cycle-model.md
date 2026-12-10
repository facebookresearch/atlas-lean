# Identifiability of a two-phase cell-cycle model

This page asks which parameters of a two-phase reaction–diffusion model of the cell cycle can be recovered when only the total cell density is measured, as in a typical scratch assay.

**Setting.** Cells move by linear diffusion on $x \in [0,L]$ for $t > 0$, with homogeneous Neumann (no-flux) boundary conditions and general initial conditions $r(x,0) = r_0(x)$ and $g(x,0) = g_0(x)$. Here $r(x,t)$ is the density of cells in G1 phase (red) and $g(x,t)$ is the density of cells in S/G2/M phase (green). The constants $D_1$ and $D_2$ are the diffusion coefficients of the two phases, $k_1$ is the G1 to G2 transition rate and $k_2$ is the mitotic rate of green cells. A parameter, or parameter combination, is *structurally identifiable* if it is determined by the noise-free observation for generic initial conditions. The *input–output equation* is a polynomial relation among partial derivatives of the observed output only, obtained by eliminating the unobserved states, and its coefficients are the identifiable combinations.

**Notation.** Subscripts denote partial derivatives: $r_t = \partial r/\partial t$, $r_{xx} = \partial^2 r/\partial x^2$, $g_t = \partial g/\partial t$, $g_{xx} = \partial^2 g/\partial x^2$, $n_t = \partial n/\partial t$, $n_{tt} = \partial^2 n/\partial t^2$, $n_{xx} = \partial^2 n/\partial x^2$, $n_{xxt} = \partial^3 n/\partial x^2 \partial t$ and $n_{xxxx} = \partial^4 n/\partial x^4$.

**Proposition.** For cells in two phases, $r_t = D_1 r_{xx} - k_1 r + 2k_2 g$ and $g_t = D_2 g_{xx} + k_1 r - k_2 g$, observed only through $n = r + g$, the input–output equation is

$$0 = -k_1 k_2\, n + (k_1 + k_2)\, n_t + n_{tt} - (D_2 k_1 + D_1 k_2)\, n_{xx} - (D_1 + D_2)\, n_{xxt} + D_1 D_2\, n_{xxxx},$$

so $k_1 k_2$, $k_1 + k_2$, $D_2 k_1 + D_1 k_2$, $D_1 + D_2$ and $D_1 D_2$ are identifiable, and hence all four parameters are locally identifiable, whereas without diffusion only $k_1 k_2$ and $k_1 + k_2$ are.

## Expansion

The spatial terms of the input–output equation add identifiable combinations to those of the model without diffusion. In this example, the distinct diffusivities of the two phases make the transition rates individually recoverable.

## Sources

- A. P. Browning, M. Tască, C. Falcó, R. E. Baker, "Structural identifiability analysis of linear reaction-advection-diffusion processes in mathematical biology", *Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences* 480(2286) (2024), 20230911, Section 2.1 (Linear cell-cycle model), <https://doi.org/10.1098/rspa.2023.0911> (preprint arXiv:2309.15326).
