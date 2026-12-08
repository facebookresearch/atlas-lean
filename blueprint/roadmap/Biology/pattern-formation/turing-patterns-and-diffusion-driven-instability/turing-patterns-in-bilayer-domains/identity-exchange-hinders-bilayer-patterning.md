# Identity exchange hinders bilayer patterning

This page concerns a surface-driven Turing instability in a thin surface layer weakly coupled to a thin bulk layer, when both uncoupled layers have the same equilibrium. It asks whether switching on the coupling helps or hinders pattern formation when all surface species cross the interface at the same rate.

**Setting.** On an interval $(0,L)$, a surface layer with $n$ species $u_S$ and a thin bulk layer with $m \ge n$ species $u_B$ (the first $n$ of which, $\tilde u_B$, can cross the interface; $\tilde u_S$ denotes $u_S$ padded with zeros) evolve by

$$\partial_t u_S = f_S(u_S) + \eta A(\tilde u_B - u_S) + \partial_x\bigl(D_S(u_S)\partial_x u_S\bigr),$$

$$\partial_t u_B = f_B(u_B) + \eta \tilde B(\tilde u_S - u_B) + \partial_x\bigl(D_B(u_B)\partial_x u_B\bigr),$$

with reaction terms $f_S$, $f_B$, coupling strength $\eta \ge 0$, nonnegative exchange matrices $A$, $\tilde B$, and diffusion matrices $D_S$, $D_B$ that may contain cross-diffusion terms. Let $w^*(\eta) = (u_S^*(\eta), u_B^*(\eta))$ be a homogeneous equilibrium, $J_S$ the Jacobian of $f_S$ there, and for the squared wavenumber $\xi$ set $P_0 = \xi D_S - J_S$ (evaluated at $\eta = 0$), with $|P_0|$ its determinant and $I$ the identity matrix. As in [First-order Turing threshold shift in bilayers](first-order-turing-threshold-shift-in-bilayers.md), the uncoupled surface layer undergoes a surface-driven Turing bifurcation as a diffusion coefficient $\delta$ crosses $\delta_c(0)$ at squared wavenumber $\xi_c(0)$, under the transversality condition, and $\eta \mapsto \delta_c(\eta)$ is the curve of critical values of $\delta$ for the coupled system, with $\partial_\delta|P_0|$ evaluated at $(\xi_c(0), \delta_c(0))$. Surface patterning occurs on the side of $\delta_c(0)$ where $|P_0|$ becomes negative, so coupling helps patterning when $\delta_c'(0)$ and $\partial_\delta|P_0|$ have the same sign and hinders it when they have opposite signs.

**Proposition.** If $u_S^*(0) = \tilde u_B^*(0)$ and $A = I$ (all surface species exchange equally), then $\delta_c'(0)$ and $\partial_\delta|P_0|$ have opposite signs: coupling always makes patterning harder.

## Depends on

- [Diffusion-driven instability (Turing 1952)](../turing-instability.md)
- [First-order Turing threshold shift in bilayers](first-order-turing-threshold-shift-in-bilayers.md)

## Proof depends on

- [First-order Turing threshold shift in bilayers](first-order-turing-threshold-shift-in-bilayers.md)

## Expansion

With $A = I$, $\operatorname{co}(P_0)\cdot I$ is the sum of principal $(n-1)$-minors of $P_0$, which equals the product of its nonzero eigenvalues; at criticality these have positive real part, giving a positive numerator and the claim.

## Sources

- A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney, S. Seirin-Lee, "Turing pattern formation in reaction-cross-diffusion systems with a bilayer geometry", *Bulletin of Mathematical Biology* (2024), Proposition 2, <https://doi.org/10.1007/s11538-023-01237-1> (PMC10764571).
