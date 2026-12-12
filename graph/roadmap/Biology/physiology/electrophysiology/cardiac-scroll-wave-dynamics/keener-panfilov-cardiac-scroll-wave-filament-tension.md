# Keener–Panfilov cardiac scroll wave filament tension theorem

This node covers J. P. Keener's asymptotic filament-motion theorem (1988) and the negative-tension Winfree-turbulence criterion of V. N. Biktashev, A. V. Holden, and H. Zhang (1994) and A. V. Panfilov (1998) for three-dimensional scroll waves in excitable cardiac reaction–diffusion media $\partial_t u = D \Delta u + F(u)$ on $\mathbb{R}^3$. A 3D scroll wave rotates around a one-dimensional organizing curve (its *filament*) $\mathbf{R}(s, t) \subset \mathbb{R}^3$ with local curvature $\kappa$ and unit normal and binormal vectors $(\mathbf{N}, \mathbf{B})$. Applying a singular perturbation expansion in small filament curvature $\kappa \ll 1$ and imposing Fredholm-alternative solvability against the two translational adjoint Goldstone modes (response functions) of the underlying 2D spiral wave, Keener proved that the filament moves normally according to the geometric curve-shortening law

$$
\frac{\partial \mathbf{R}}{\partial t} \cdot \mathbf{N} = \alpha\,\kappa, \qquad \frac{\partial \mathbf{R}}{\partial t} \cdot \mathbf{B} = \beta\,\kappa,
$$

where the *filament tension* $\alpha$ is given by an explicit inner product of the diffusion matrix $D$ with the spiral wave's translational eigenmodes and adjoint response functions. When $\alpha > 0$, closed scroll rings shrink and vanish (stabilizing myocardial conduction); when $\alpha < 0$ (negative filament tension, occurring at low excitability), filaments spontaneously lengthen, buckle, and multiply into 3D spatiotemporal chaos (cardiac fibrillation).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Frenet–Serret moving-frame transformation of a 3D excitable reaction–diffusion PDE $\partial_t u = D\Delta u + F(u)$ around a smoothly curved scroll-wave filament $\mathbf{R}(s, t)$.
2. Translational Euclidean symmetry modes ($\partial_x u_0, \partial_y u_0$) of the 2D rigidly rotating spiral wave and their adjoint nullspace (response functions) in $L^2(\mathbb{R}^2)$.
3. Fredholm-alternative solvability derivation of Keener's normal and binormal velocity law $V_N = \alpha\kappa, V_B = \beta\kappa$ and proof of the $\alpha > 0$ (shrinking/stable) vs. $\alpha < 0$ (buckling/Winfree turbulence) dichotomy.

## Sources

- J. P. Keener, "The dynamics of three-dimensional scroll waves in excitable media", *Physica D* 31 (1988), 269–276.
- V. N. Biktashev, A. V. Holden, and H. Zhang, "Tension of organizing filaments of scroll waves", *Philosophical Transactions of the Royal Society of London A* 347 (1994), 611–630.
