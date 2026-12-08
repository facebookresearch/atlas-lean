# First-order Turing threshold shift in bilayers

This page concerns a thin surface layer weakly coupled to a thin bulk layer by linear exchange across their interface. It asks how the critical value of the bifurcation parameter of a surface-driven Turing instability moves, to first order, when the coupling strength is switched on.

**Model.** On an interval $(0,L)$, a surface layer with $n$ species $u_S$ and a thin bulk layer with $m \ge n$ species $u_B$ (the first $n$ of which, $\tilde u_B$, can cross the interface; $\tilde u_S$ denotes $u_S$ padded with zeros) evolve by

$$\partial_t u_S = f_S(u_S) + \eta A(\tilde u_B - u_S) + \partial_x\bigl(D_S(u_S)\partial_x u_S\bigr),$$

$$\partial_t u_B = f_B(u_B) + \eta \tilde B(\tilde u_S - u_B) + \partial_x\bigl(D_B(u_B)\partial_x u_B\bigr),$$

with reaction terms $f_S$, $f_B$, coupling strength $\eta \ge 0$, nonnegative exchange matrices $A$, $\tilde B$, and diffusion matrices $D_S$, $D_B$ that may contain cross-diffusion (e.g. chemotaxis) terms. Let $w^*(\eta) = (u_S^*(\eta), u_B^*(\eta))$ be a homogeneous equilibrium depending on $\eta$, and let $u_S^{*\prime}(0)$ be the derivative of its surface part at $\eta = 0$ (the equilibrium drift). Let $J_S, J_B$ be the Jacobians of $f_S$, $f_B$ at this equilibrium, and for the squared wavenumber $\xi$ set $P_0 = \xi D_S - J_S$, $Q_0 = \xi D_B - J_B$ (evaluated at $\eta = 0$), with $|M|$ the determinant of $M$. Write $\operatorname{co}(M)$ for the cofactor matrix, $M \cdot N = \operatorname{Tr}(M^{\mathsf T}N)$, and $\nabla_u|P_0|$ for the gradient of $|P_0|$ with respect to the surface equilibrium concentrations at which $D_S$ and $J_S$ are evaluated. For a given $\eta$, $\delta_c(\eta)$ is the critical value of the bifurcation parameter $\delta$ at which growth rate $0$ solves the dispersion relation of the coupled system while all other solutions have negative real part (a Turing bifurcation).

**Proposition.** Suppose the uncoupled surface layer undergoes a Turing bifurcation as a diffusion coefficient $\delta$ crosses $\delta_c(0)$ at squared wavenumber $\xi_c(0)$, i.e. $|P_0| = \partial_\xi|P_0| = 0$ while $|Q_0| \ne 0$ (surface-driven symmetry breaking), with the transversality condition $\partial^2_{\xi\xi}|P_0|\,\partial_\delta|P_0| \ne 0$. Then the critical value extends to a differentiable curve $\eta \mapsto \delta_c(\eta)$ near $0$, and

$$\delta_c'(0) = -\frac{\operatorname{co}(P_0)\cdot A + u_S^{*\prime}(0)\cdot\nabla_{u}|P_0|}{\partial_\delta|P_0|},$$

evaluated at $(\xi_c(0), \delta_c(0))$. To first order the shift does not depend on the bulk parameters except through the equilibrium drift $u_S^{*\prime}(0)$.

## Depends on

- [Diffusion-driven instability (Turing 1952)](../turing-instability.md)

## Proof depends on

None.

## Expansion

Linearising about $w^*(\eta)$ in Fourier modes gives a block dispersion matrix whose determinant $a_0(\eta, w^*, \xi, \delta)$ at growth rate $0$ must satisfy $a_0 = \partial_\xi a_0 = 0$ at a Turing point. At $\eta = 0$ it factorises as $|P_0||Q_0|$, and Jacobi's formula $\frac{d}{dh}|M(h)| = \operatorname{co}(M)\cdot M'(h)$ gives $\partial_\eta a_0|_{\eta=0} = |Q_0|\operatorname{co}(P_0)\cdot A + |P_0|\operatorname{co}(Q_0)\cdot\tilde B$. Differentiating the two critical relations in $\eta$, the term with $|P_0| = 0$ drops and the implicit function theorem (enabled by transversality) yields the formula. Unequal layer equilibria add the drift term, which can either promote or suppress patterning depending on the direction of the concentration mismatch.

## Sources

- A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney, S. Seirin-Lee, "Turing pattern formation in reaction-cross-diffusion systems with a bilayer geometry", *Bulletin of Mathematical Biology* (2024), Proposition 1 (Eq. (28)), <https://doi.org/10.1007/s11538-023-01237-1> (PMC10764571).
