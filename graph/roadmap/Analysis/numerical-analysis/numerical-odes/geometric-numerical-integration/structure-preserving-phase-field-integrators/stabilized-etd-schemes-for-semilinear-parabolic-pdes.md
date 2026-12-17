# Stabilized exponential time differencing schemes for semilinear parabolic PDEs

Adding and subtracting a linear stabilization term $\kappa u$ in a semilinear evolution $u_t = L_h u + f(u)$ and integrating the stiff linear operator $L_\kappa = L_h - \kappa I$ exactly via matrix $\varphi$-functions defines the stabilized ETD1 and ETD-RK2 time-stepping schemes.

Let $M \ge 1$, let $L_h \in \mathbb{R}^{M \times M}$ be a spatial discretization of a linear elliptic diffusion operator (for instance, $\varepsilon^2 \Delta_h$ for the Allen–Cahn equation), and let $f : \mathbb{R} \to \mathbb{R}$ act componentwise on $u \in \mathbb{R}^M$ in the semi-discrete semilinear system

$$
u'(t) = L_h u(t) + f(u(t)), \qquad u(0) = u^0 \in \mathbb{R}^M.
$$

Given a stabilization parameter $\kappa > 0$, rewrite the system identically as

$$
u'(t) = L_\kappa u(t) + N_\kappa(u(t)), \qquad L_\kappa = L_h - \kappa I, \qquad N_\kappa(u) = f(u) + \kappa u.
$$

**(1) Matrix $\varphi$-functions.** For a matrix $Z \in \mathbb{R}^{M \times M}$, define the entire matrix functions

$$
\varphi_0(Z) = e^Z, \qquad \varphi_1(Z) = \int_0^1 e^{(1 - \theta) Z}\,d\theta, \qquad \varphi_2(Z) = \int_0^1 e^{(1 - \theta) Z}\,\theta\,d\theta,
$$

which for invertible $Z$ satisfy $\varphi_1(Z) = Z^{-1}(e^Z - I)$ and $\varphi_2(Z) = Z^{-2}(e^Z - I - Z)$.

**(2) Stabilized ETD1 (first-order exponential Euler).** For time step $\Delta t > 0$, approximating $N_\kappa(u(t_n + s)) \approx N_\kappa(u^n)$ in the Duhamel variation-of-constants formula yields

$$
u^{n+1} = \varphi_0(\Delta t\, L_\kappa)\, u^n + \Delta t\, \varphi_1(\Delta t\, L_\kappa)\, N_\kappa(u^n).
$$

**(3) Stabilized ETD-RK2 (second-order exponential Runge–Kutta).** Approximating $N_\kappa$ linearly between $u^n$ and the ETD1 stage $\tilde{u}^{n+1}$ yields

$$
\tilde{u}^{n+1} = \varphi_0(\Delta t\, L_\kappa)\, u^n + \Delta t\, \varphi_1(\Delta t\, L_\kappa)\, N_\kappa(u^n),
$$

$$
u^{n+1} = \tilde{u}^{n+1} + \Delta t\, \varphi_2(\Delta t\, L_\kappa)\,\bigl(N_\kappa(\tilde{u}^{n+1}) - N_\kappa(u^n)\bigr).
$$

## Depends on

- [Ginzburg–Landau free energy and phase-field gradient flows](../../../../partial-differential-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/ginzburg-landau-free-energy-and-phase-field-flows.md)
- [Five-point Laplacian](../../../finite-difference-and-finite-volume-methods/numerical-boundary-value-problems/five-point-laplacian.md)

## Proof depends on

None.

## Sources

- [Q. Du, L. Ju, X. Li and Z. Qiao, *Maximum Principle Preserving Exponential Time Differencing Schemes for the Nonlocal Allen–Cahn Equation*, SIAM J. Numer. Anal. 57(2) (2019), 875–898](https://doi.org/10.1137/18m118236x), Section 2.
- [Q. Du, L. Ju, X. Li and Z. Qiao, *Maximum Bound Principles for a Class of Semilinear Parabolic Equations and Exponential Time-Differencing Schemes*, SIAM Review 63(2) (2021), 317–359](https://doi.org/10.1137/19m1243750), Section 3.1.
