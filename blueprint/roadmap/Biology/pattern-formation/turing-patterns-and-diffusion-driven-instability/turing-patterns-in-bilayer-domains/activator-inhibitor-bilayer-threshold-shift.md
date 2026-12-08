# Activator-inhibitor bilayer threshold shift

This page concerns a two-species activator–inhibitor surface layer weakly coupled to a thin bulk layer, with each surface species exchanged at its own rate. It asks how the critical inhibitor diffusion for Turing patterning moves when the coupling is switched on.

**Setting.** On an interval $(0,L)$, a surface layer with species $u_S$ and a thin bulk layer with species $u_B$ (whose first components $\tilde u_B$ can cross the interface; $\tilde u_S$ denotes $u_S$ padded with zeros) evolve by

$$\partial_t u_S = f_S(u_S) + \eta A(\tilde u_B - u_S) + \partial_x\bigl(D_S(u_S)\partial_x u_S\bigr),$$

$$\partial_t u_B = f_B(u_B) + \eta \tilde B(\tilde u_S - u_B) + \partial_x\bigl(D_B(u_B)\partial_x u_B\bigr),$$

with coupling strength $\eta \ge 0$, nonnegative exchange matrices $A$, $\tilde B$, and diffusion matrices $D_S$, $D_B$. Here the surface has two species $u_S = (u, v)$, an activator $u$ and an inhibitor $v$, with reaction terms $f_S = (f, g)$; subscripts $u$, $v$ denote partial derivatives at the homogeneous equilibrium, so $J_S$ has rows $(f_u, f_v)$ and $(g_u, g_v)$. The diffusion matrix is $D_S = \operatorname{diag}(1, d_v)$, and the bifurcation parameter is $\delta = d_v$. Shared equilibria means $u_S^*(0) = \tilde u_B^*(0)$. For the squared wavenumber $\xi$ set $P_0 = \xi D_S - J_S$ (at $\eta = 0$), with $|P_0|$ its determinant. The uncoupled surface undergoes a Turing bifurcation at critical inhibitor diffusion $\delta_c(0)$ and squared wavenumber $\xi_c(0) > 0$, and $\eta \mapsto \delta_c(\eta)$ is the curve of critical values for the coupled system from [First-order Turing threshold shift in bilayers](first-order-turing-threshold-shift-in-bilayers.md), with $\alpha, \beta \ge 0$ the exchange rates of activator and inhibitor.

**Proposition.** For two surface species with activator diffusion $1$, inhibitor diffusion $\delta = d_v$ satisfying the classical Turing conditions ($f_u > 0$, $g_v < 0$), shared equilibria and $A = \operatorname{diag}(\alpha, \beta)$,

$$\partial_\delta|P_0| < 0, \qquad \delta_c'(0) = \frac{\alpha\,\delta_c(0) - \beta}{\xi_c(0)},$$

which for $\alpha > 0$ is $\alpha\,\frac{\delta_c(0)}{\xi_c(0)}\Bigl(1 - \frac{\beta/\alpha}{\delta_c(0)}\Bigr)$, so the coupling raises the inhibitor-diffusion threshold (inhibits patterning) iff $\beta < \alpha\,\delta_c(0)$, i.e. unless the inhibitor leaks through the interface fast enough relative to the activator.

## Depends on

- [Diffusion-driven instability (Turing 1952)](../turing-instability.md)
- [First-order Turing threshold shift in bilayers](first-order-turing-threshold-shift-in-bilayers.md)

## Proof depends on

- [First-order Turing threshold shift in bilayers](first-order-turing-threshold-shift-in-bilayers.md)

## Expansion

Here $\operatorname{co}(P_0)\cdot A = \alpha(\xi\delta - g_v) + \beta(\xi - f_u)$ and $\partial_\delta|P_0| = \xi(\xi - f_u)$, which combined with the classical relation $\xi_c = (\delta_c f_u + g_v)/(2\delta_c)$ gives the formula.

## Sources

- A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney, S. Seirin-Lee, "Turing pattern formation in reaction-cross-diffusion systems with a bilayer geometry", *Bulletin of Mathematical Biology* (2024), Proposition 3 (Eq. (33)), <https://doi.org/10.1007/s11538-023-01237-1> (PMC10764571).
