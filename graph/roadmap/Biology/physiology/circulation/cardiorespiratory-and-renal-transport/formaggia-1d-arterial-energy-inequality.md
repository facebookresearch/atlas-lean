# Formaggia-Gerbeau-Nobile-Quarteroni energy estimate for 1D arterial models

For the one-dimensional model of flow in compliant arteries, kinetic plus elastic wall energy decreases by viscous dissipation and changes only through boundary fluxes of total pressure, giving stability for boundary conditions with nonpositive flux.

Let $A(x,t)>0$ and $Q(x,t)=Au$ be smooth on $[0,L]\times[0,T]$ and satisfy $A_t+Q_x=0$, $Q_t+(Q^2/A)_x+\frac A\rho p(A)_x=-K_RQ/A$, with density $\rho>0$, friction parameter $K_R\ge0$ and a tube law $p$ with $p'>0$ and $p(A_0)=0$. Put $\psi(A)=\int_{A_0}^{A}p(s)\,ds$, $p_t=p(A)+\rho u^2/2$ and

$$
\mathcal E(t)=\int_0^L\Bigl(\frac\rho2Au^2+\psi(A)\Bigr)dx .
$$

**Theorem (Formaggia, Gerbeau, Nobile and Quarteroni, 2001).** Under the hypotheses above, for all $t\in[0,T]$,

$$
\frac{d\mathcal E}{dt}+\rho K_R\int_0^Lu^2\,dx=Q(0,t)\,p_t(0,t)-Q(L,t)\,p_t(L,t),
$$

so $\mathcal E$ is nonincreasing whenever the boundary conditions make the right-hand side nonpositive.

## Depends on

- [One-dimensional blood-flow model with viscous damping and a power-law tube law](../mathematical-hemodynamics/reduced-arterial-models/damped-one-dimensional-blood-flow-model.md)

## Proof depends on

- [One-dimensional blood-flow model with viscous damping and a power-law tube law](../mathematical-hemodynamics/reduced-arterial-models/damped-one-dimensional-blood-flow-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. One-dimensional mass and momentum balance for flow in compliant arteries with viscous friction
2. Energy identity combining kinetic and elastic wall energy with nonnegative dissipation and boundary fluxes of total pressure
3. Energy decay for boundary conditions making the boundary flux nonpositive

## Sources

- [L. Formaggia, J.-F. Gerbeau, F. Nobile and A. Quarteroni, *On the coupling of 3D and 1D Navier-Stokes equations for flow problems in compliant vessels*, Comput. Methods Appl. Mech. Engrg. 191 (2001), 561-582](https://doi.org/10.1016/S0045-7825(01)00302-4)
