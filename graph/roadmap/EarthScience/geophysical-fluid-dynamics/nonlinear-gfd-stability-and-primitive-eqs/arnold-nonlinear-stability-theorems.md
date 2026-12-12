# Arnol'd's first and second nonlinear stability theorems

A steady two-dimensional Euler or equivalent-barotropic quasi-geostrophic flow whose streamfunction is a function of its (potential) vorticity with derivative bounded away from zero, positive or sufficiently negative, is nonlinearly Lyapunov stable in an energy–enstrophy norm.

## Statement

Let $D\subset\mathbb{R}^2$ be a bounded, simply connected domain with $C^\infty$ boundary, and let $\lambda_1>0$ be the smallest eigenvalue of $-\Delta$ on $D$ with homogeneous Dirichlet boundary condition. Fix a constant $\kappa\ge0$ (an inverse deformation radius) and a function $b\in C^1(\bar D)$ (for example $b=\beta y$ plus a topographic term). For a streamfunction $\psi$ vanishing on $\partial D$, define the potential vorticity $q=\Delta\psi-\kappa^2\psi+b$ and the velocity $\mathbf{u}=(-\partial_y\psi,\partial_x\psi)$. The evolution equation is

$$
\partial_tq+\mathbf{u}\cdot\nabla q=0;
$$

for $\kappa=0$ and $b=0$ it is the vorticity form of the two-dimensional incompressible Euler equations, and in general it is the equivalent-barotropic quasi-geostrophic equation. A classical solution on $[0,T)$, with $0<T\le\infty$, is a pair with $\psi\in C^1([0,T);C^2(\bar D))$, $\psi(\cdot,t)=0$ on $\partial D$, and $q\in C^1(\bar D\times[0,T))$ satisfying the equation.

Let $\psi_s\in C^2(\bar D)$ with $\psi_s=0$ on $\partial D$ and $q_s=\Delta\psi_s-\kappa^2\psi_s+b\in C^1(\bar D)$, and suppose there is $\Phi\in C^1(\mathbb{R})$ with $\psi_s=\Phi(q_s)$ on $\bar D$; then $\mathbf{u}_s\cdot\nabla q_s=0$, so $(\psi_s,q_s)$ is a steady solution. For a classical solution put $\psi'=\psi-\psi_s$, $q'=q-q_s=\Delta\psi'-\kappa^2\psi'$ and

$$
E(t)=\int_D\left(|\nabla\psi'(\cdot,t)|^2+\kappa^2\psi'(\cdot,t)^2\right)dx,\qquad Z(t)=\int_Dq'(\cdot,t)^2\,dx.
$$

(a) First theorem. If there are constants $0<c\le C<\infty$ with $c\le\Phi'(s)\le C$ for all $s\in\mathbb{R}$, then every classical solution satisfies, for all $t\in[0,T)$,

$$
E(t)+c\,Z(t)\le E(0)+C\,Z(0).
$$

(b) Second theorem. If there are constants $C\ge c>(\lambda_1+\kappa^2)^{-1}$ with $c\le-\Phi'(s)\le C$ for all $s\in\mathbb{R}$, then every classical solution satisfies, for all $t\in[0,T)$,

$$
\left(c-\frac{1}{\lambda_1+\kappa^2}\right)Z(t)\le C\,Z(0).
$$

In both cases the steady flow is Lyapunov stable with respect to the norms above. The proof uses the conserved energy–Casimir functional $H[q]=\frac{1}{2}\int_D\left(|\nabla\psi|^2+\kappa^2\psi^2\right)dx+\int_DG(q)\,dx$ with $G'=\Phi$, for which

$$
H[q]-H[q_s]=\frac{1}{2}E+\int_D\left[G(q_s+q')-G(q_s)-G'(q_s)\,q'\right]dx,
$$

together with the bounds $\frac{c}{2}q'^2\le G(q_s+q')-G(q_s)-G'(q_s)q'\le\frac{C}{2}q'^2$ in case (a), the reversed bounds in case (b), and the Poincaré-type inequality $E\le Z/(\lambda_1+\kappa^2)$.

## Depends on

- [The vorticity equation of an ideal incompressible fluid](../../../Physics/fluid-mechanics/rotational-fluid-motion/vorticity-equation-of-an-ideal-incompressible-fluid.md)
- [Continuous three-dimensional quasi-geostrophic potential vorticity equation](../potential-vorticity-and-baroclinic-instability/quasi-geostrophic-potential-vorticity-equation.md)
- [Energy and enstrophy conservation in a quasigeostrophic channel](../quasigeostrophic-energy-and-enstrophy/energy-and-enstrophy-conservation-in-a-quasigeostrophic-channel.md)

## Proof depends on

- [Energy and enstrophy conservation in a quasigeostrophic channel](../quasigeostrophic-energy-and-enstrophy/energy-and-enstrophy-conservation-in-a-quasigeostrophic-channel.md)

## Sources

- V. I. Arnol'd, *Conditions for nonlinear stability of stationary plane curvilinear flows of an ideal fluid*, Doklady Akademii Nauk SSSR 162 (1965); English translation in Soviet Mathematics Doklady 6 (1965).
- V. I. Arnol'd, *On an a priori estimate in the theory of hydrodynamical stability*, Izvestiya Vysshikh Uchebnykh Zavedenii, Matematika (1966); English translation in American Mathematical Society Translations, Series 2, 79 (1969).
- D. D. Holm, J. E. Marsden, T. Ratiu and A. Weinstein, *Nonlinear stability of fluid and plasma equilibria*, Physics Reports 123 (1985).
- M. E. McIntyre and T. G. Shepherd, *An exact local conservation theorem for finite-amplitude disturbances to non-parallel shear flows, with remarks on Hamiltonian structure and on Arnol'd's stability theorems*, Journal of Fluid Mechanics 181 (1987).
- V. I. Arnold and B. A. Khesin, *Topological Methods in Hydrodynamics*, Applied Mathematical Sciences 125, Springer (1998).
