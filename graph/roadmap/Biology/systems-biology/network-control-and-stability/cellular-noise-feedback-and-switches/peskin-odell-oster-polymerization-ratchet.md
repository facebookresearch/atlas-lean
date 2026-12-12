# Peskin–Odell–Oster and Mogilner–Oster Brownian polymerization ratchet theorem

This node covers the Brownian polymerization ratchet force–velocity theorem of C. S. Peskin, G. M. Odell, and G. F. Oster (1993) and its elastic-filament extension by A. Mogilner and G. Oster (1996) explaining force generation by growing actin and microtubule filaments against cellular membranes. Consider a rigid polymerizing filament extending by monomer step length $\delta > 0$ with association rate $\alpha = k_{\text{on}} M$ and dissociation rate $\beta = k_{\text{off}}$ behind a diffusing load (barrier) with diffusivity $D$ pushed backward by constant opposing force $f > 0$. Solving the steady-state drift–diffusion Fokker–Planck equation for the gap $x \ge 0$ between tip and barrier in the fast-diffusion limit ($D / \delta^2 \gg \alpha$) yields the exact ratchet velocity and thermodynamic stall force:

$$
v(f) = \delta\,\bigl(\alpha\, e^{-f\delta / (k_B T)} - \beta\bigr), \qquad f_{\text{stall}} = \frac{k_B T}{\delta}\,\ln\!\left(\frac{\alpha}{\beta}\right),
$$

with exact closed-form velocity for arbitrary finite diffusion constant $D$ (and exact angle-dependent force–velocity curve for thermally fluctuating elastic filaments in Mogilner–Oster).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Formulation of the Peskin–Odell–Oster gap drift–diffusion Fokker–Planck boundary-value problem with reflecting barrier at $x = 0$ and polymerization jumps of size $\delta$ on $x \ge \delta$.
2. Exact closed-form solution for the steady-state gap density and polymerization velocity $v(f)$ for general $D > 0$.
3. Fast-diffusion asymptotic limit $v(f) = \delta(\alpha e^{-f\delta/(k_B T)} - \beta)$, exact stall force $f_{\text{stall}} = \frac{k_B T}{\delta}\ln(\alpha/\beta)$, and Mogilner–Oster elastic-filament bending generalization.

## Sources

- C. S. Peskin, G. M. Odell, and G. F. Oster, "Cellular motions and thermal fluctuations: the Brownian ratchet", *Biophysical Journal* 65 (1993), 316–324.
- A. Mogilner and G. Oster, "Cell motility driven by actin polymerization", *Biophysical Journal* 71 (1996), 3030–3045.
