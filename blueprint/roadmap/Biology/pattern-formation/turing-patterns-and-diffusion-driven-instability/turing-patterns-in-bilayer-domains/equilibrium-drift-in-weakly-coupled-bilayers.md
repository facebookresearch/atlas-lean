# Equilibrium drift in weakly coupled bilayers

This page concerns the homogeneous equilibrium of a thin surface layer coupled to a thin bulk layer by linear exchange. It asks when this equilibrium persists as the coupling strength grows from zero, and how fast its surface part moves at zero coupling.

**Model.** On an interval $(0,L)$, a surface layer with $n$ species $u_S$ and a thin bulk layer with $m \ge n$ species $u_B$ (the first $n$ of which, $\tilde u_B$, can cross the interface; $\tilde u_S$ denotes $u_S$ padded with zeros) evolve by

$$\partial_t u_S = f_S(u_S) + \eta A(\tilde u_B - u_S) + \partial_x\bigl(D_S(u_S)\partial_x u_S\bigr),$$

$$\partial_t u_B = f_B(u_B) + \eta \tilde B(\tilde u_S - u_B) + \partial_x\bigl(D_B(u_B)\partial_x u_B\bigr),$$

with reaction terms $f_S$, $f_B$, coupling strength $\eta \ge 0$, nonnegative exchange matrices $A$, $\tilde B$, and diffusion matrices $D_S$, $D_B$. This 1D–1D system is the thin-bulk limit of a 1D surface over a 2D bulk with a linear flux condition at the interface. A homogeneous equilibrium $w^*(\eta) = (u_S^*(\eta), u_B^*(\eta))$ solves $f_S(u_S^*) + \eta A(\tilde u_B^* - u_S^*) = 0$ and $f_B(u_B^*) + \eta \tilde B(\tilde u_S^* - u_B^*) = 0$; at $\eta = 0$ the two layers are uncoupled and $w^*(0)$ is assumed to exist. The equilibrium curve is a differentiable map $\eta \mapsto w^*(\eta)$, defined on an interval $[0, \eta_0)$ with $\eta_0 > 0$, that solves these equations, and $u_S^{*\prime}(0)$ is the derivative of its surface part at $\eta = 0$. Here $J_S$ and $J_B$ are the Jacobians of $f_S$ at $u_S^*(0)$ and of $f_B$ at $u_B^*(0)$.

**Proposition.** If $f_S$ and $f_B$ have continuous derivatives near $u_S^*(0)$ and $u_B^*(0)$, and $J_S$ and $J_B$ are invertible, the equilibrium curve exists for small $\eta$ with $u_S^{*\prime}(0) = J_S^{-1}A\bigl(u_S^*(0) - \tilde u_B^*(0)\bigr)$. It vanishes when the two uncoupled layers share the same equilibrium, which is always the case for a surface over a 2D bulk.

## Depends on

None.

## Proof depends on

None.

## Expansion

This is the implicit function theorem applied to the equilibrium equations.

## Sources

- A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney, S. Seirin-Lee, "Turing pattern formation in reaction-cross-diffusion systems with a bilayer geometry", *Bulletin of Mathematical Biology* (2024), Proposition 5, <https://doi.org/10.1007/s11538-023-01237-1> (PMC10764571).
