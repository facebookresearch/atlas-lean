# Keener's filament motion law and Biktashev–Holden–Zhang filament tension

This node covers J. P. Keener's asymptotic law of filament motion (1988), the filament-tension analysis of V. N. Biktashev, A. V. Holden, and H. Zhang (1994), and the expanding scroll rings found in numerical simulations by A. V. Panfilov and A. N. Rudenko (1987), for three-dimensional scroll waves in excitable reaction–diffusion media $\partial_t u = D \Delta u + F(u)$ on $\mathbb{R}^3$ modelling cardiac tissue. A 3D scroll wave rotates around a one-dimensional organizing curve (its *filament*) $\mathbf{R}(s, t) \subset \mathbb{R}^3$ with local curvature $\kappa$ and unit normal and binormal vectors $(\mathbf{N}, \mathbf{B})$. By a singular perturbation expansion in small filament curvature $\kappa \ll 1$, imposing Fredholm-alternative solvability against the response functions (adjoint translational Goldstone modes) of the underlying 2D spiral wave, Keener derived formally that an untwisted filament moves according to

$$
\frac{\partial \mathbf{R}}{\partial t} \cdot \mathbf{N} = \alpha\,\kappa, \qquad \frac{\partial \mathbf{R}}{\partial t} \cdot \mathbf{B} = \beta\,\kappa,
$$

where the *filament tension* $\alpha$ and the coefficient $\beta$ are explicit inner products of the diffusion matrix $D$ with the spiral wave's translational eigenmodes and adjoint response functions. This is a formal asymptotic derivation, not a proof. Under this law, Biktashev, Holden, and Zhang showed that the filament length $L$ evolves by $dL/dt = -\alpha \int \kappa^2\, ds$: when $\alpha > 0$, closed filaments shorten and scroll rings shrink and vanish; when $\alpha < 0$ (negative filament tension), filaments lengthen, the mechanism they proposed for three-dimensional scroll-wave turbulence (fibrillation). Panfilov and Rudenko had observed this gradual extension of scroll-ring filaments numerically in a modified FitzHugh–Nagumo model.

## Depends on

- [Response-function drift forces for spiral waves](response-function-drift-forces-for-spiral-waves.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Frenet–Serret moving-frame transformation of a 3D excitable reaction–diffusion PDE $\partial_t u = D\Delta u + F(u)$ around a smoothly curved scroll-wave filament $\mathbf{R}(s, t)$.
2. Translational Euclidean symmetry modes ($\partial_x u_0, \partial_y u_0$) of the 2D rigidly rotating spiral wave and their adjoint nullspace (response functions), as set up in [Response-function drift forces for spiral waves](response-function-drift-forces-for-spiral-waves.md).
3. Fredholm-alternative solvability derivation (formal asymptotics) of Keener's normal and binormal velocity law $V_N = \alpha\kappa, V_B = \beta\kappa$ for untwisted filaments, and its rigorous consequence, the length law $dL/dt = -\alpha\int\kappa^2\,ds$ with the $\alpha > 0$ (shrinking) versus $\alpha < 0$ (lengthening) dichotomy (Biktashev, Holden, and Zhang, 1994).

## Sources

- J. P. Keener, "The dynamics of three-dimensional scroll waves in excitable media", *Physica D* 31 (1988), 269–276.
- V. N. Biktashev, A. V. Holden, and H. Zhang, "Tension of organizing filaments of scroll waves", *Philosophical Transactions of the Royal Society of London A* 347 (1994), 611–630.
- A. V. Panfilov and A. N. Rudenko, "Two regimes of the scroll ring drift in the three-dimensional active media", *Physica D* 28 (1987), 215–218.
