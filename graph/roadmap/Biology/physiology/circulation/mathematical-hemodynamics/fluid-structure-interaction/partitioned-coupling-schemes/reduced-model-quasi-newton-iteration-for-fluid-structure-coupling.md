# Reduced-model quasi-Newton iteration for implicit fluid–structure coupling

This page defines an iteration that solves, at each time step, the interface equation of an implicitly coupled
fluid–structure problem by a quasi-Newton method whose approximate tangent comes from a simplified fluid model that
retains the added-mass effect.

**Interface equation.** Consider a viscous incompressible fluid in a moving domain $\Omega_F(t)$, written in an
arbitrary Lagrangian–Eulerian frame, coupled through the interface $\Sigma(t)$ with a hyperelastic structure written in
a Lagrangian frame; $\Gamma_F(t) = \partial \Omega_F(t) \setminus \Sigma(t)$ carries a prescribed traction $g$. With time step
$\delta t$, let $\mathcal{F}$ be the *fluid operator*: given an interface displacement $d_\Sigma^{n+1}$, it moves the fluid
domain (harmonic extension of the interface velocity, $\Omega_F^{n+1} = \Omega_F^n + \delta t \, w^{n+1}$), solves the fluid
equations on $\Omega_F^{n+1}$ by an implicit Euler step with interface velocity $(d^{n+1}|_{\hat \Sigma} - d^n|_{\hat \Sigma}) / \delta t$,
and returns the interface force $f_\Sigma^{n+1}$ given by the variational residual of the fluid problem on the interface.
Let $\mathcal{S}$ be the *structure operator*: given $f_\Sigma^{n+1}$, it advances the structure by a mid-point step and
returns the interface displacement. The implicit coupling at time $t^{n+1}$ is the interface equation

$$d_\Sigma^{n+1} = \mathcal{S} \circ \mathcal{F}(d_\Sigma^{n+1}), \qquad \text{that is,} \qquad R(d_\Sigma^{n+1}) = 0 \ \text{ with } \ R = I - \mathcal{S} \circ \mathcal{F}.$$

**Reduced fluid model.** On a fixed fluid domain the simplified fluid is linear and inviscid,
$\rho_F \partial_t u + \nabla p = 0$ in $\Omega_F$, $u = \partial_t d$ on $\Sigma$, $-p n = g$ on $\Gamma_F$; eliminating $u$ gives

$$- \Delta p = 0 \ \text{ in } \Omega_F, \qquad \frac{\partial p}{\partial n} = - \rho_F \frac{\partial^2 d}{\partial t^2} \cdot n \ \text{ on } \Sigma, \qquad p = - g \cdot n \ \text{ on } \Gamma_F .$$

Its linearization $\tilde{\mathcal{F}}$ maps an interface displacement increment $z$ to the pressure force of the
solution $\delta p$ of

$$\Delta \delta p = 0 \ \text{ in } \Omega_{F, k+1}^{n+1}, \qquad \frac{\partial \delta p}{\partial n} = - \frac{\rho_F}{\delta t^2} \, z \cdot n \ \text{ on } \Sigma_{k+1}^{n+1}, \qquad \delta p = 0 \ \text{ on } \Gamma_{F, k+1}^{n+1},$$

namely the functional $\langle \delta f, \hat \varphi \rangle = \int_{\Sigma_{k+1}^{n+1}} \delta p \, n \cdot \varphi \, d\sigma$.

**The iteration.** Fix $\delta t > 0$, a reference size $|d_{ref}| > 0$ and tolerances $\varepsilon > 0$ and
$\varepsilon_{lin} > 0$ (page restrictions). The fluid, structure, Laplace and structure-tangent solves below are assumed to
be available on the discretized problem, and GMRES acts on the discretized, finite-dimensional interface unknowns; this
page makes no claim that the iteration terminates or that $\tilde R$ is invertible. Given the state at $t^n$, one time
step of the **reduced-model quasi-Newton iteration** is:

1. Predict the interface position, $d_{\Sigma, 0}^{n+1} = d_\Sigma^n + \frac{3 \delta t}{2} w_\Sigma^n - \frac{\delta t}{2} w_\Sigma^{n-1}$, and set $k = 0$.
2. Evaluate the residual of the full problem: apply $\mathcal{F}$ to $d_{\Sigma, k}^{n+1}$ (move the mesh, solve the fluid,
   compute the interface force), then $\mathcal{S}$ (solve the structure, by a Newton–Raphson method if it is nonlinear,
   keeping its tangent operator $DK_{k+1}^{n+1}$), obtaining $d_{\Sigma, k+1}^{n+1}$; the residual is
   $R_k = d_{\Sigma, k}^{n+1} - d_{\Sigma, k+1}^{n+1}$.
3. If $|R_k| / |d_{ref}| \le \varepsilon$, accept and go to the next time step. Otherwise solve the approximate tangent
   problem $\tilde R \, \delta d_{\Sigma, k+1} = - R_k$ by GMRES iterates, where the product of $\tilde R$ with a vector $z$ is
   $z - \delta z$, with $\delta z$ the solution of $DK_{k+1}^{n+1} \delta z = \delta f$ and $\delta f$ the reduced fluid
   force of $z$ defined above. At the first inner index whose GMRES residual is below $\varepsilon_{lin}$ times the
   nonlinear residual, take the corresponding iterate as $\delta d_{\Sigma,k+1}$. As conventions of this page, if several
   iterates meet the condition at that index, choose any of them; if no index meets the tolerance, the inner step
   supplies no update and the outer iteration does not proceed.
4. Update $d_{\Sigma, k+1}^{n+1} = d_{\Sigma, k}^{n+1} + \lambda_k \, \delta d_{\Sigma, k+1}$, with $\lambda_k = 1$ unless a line
   search is needed to decrease the residual, and return to step 2.

The exact tangent $I - \mathcal{S}'(\mathcal{F}(d)) \, \mathcal{F}'(d)$ of the interface equation is thus replaced by
$I - \mathcal{S}'(\mathcal{F}(d)) \, \tilde{\mathcal{F}}$, which needs only Laplace solves and the structure tangent. Like the
relaxed fixed-point iterations it is compared with, it is a solver for the interface equation of the implicit coupling,
not a different time discretization.

## Depends on

- [GMRES iterate](../../../../../../LinearAlgebra/matrix-decompositions/iterative-methods-for-linear-systems/gmres/is-gmresiterate.md), for the GMRES solve of the
  approximate tangent problem in step 3, stopped at the first iterate whose linear residual meets the tolerance

## Proof depends on

## Expansion

The definition takes these mathematical interfaces as given: the discretized arbitrary Lagrangian–Eulerian
Navier–Stokes and hyperelastic structure subproblems (17)–(20) of the source, the harmonic extension of the interface
motion, the Laplace solve of the reduced model on the current fluid domain, the structure tangent solve with
$DK_{k+1}^{n+1}$, and the line search of step 4. A good expansion states or links each of them.

## Sources

- J.-F. Gerbeau and M. Vidrascu, "A quasi-Newton algorithm based on a reduced model for fluid–structure interaction
  problems in blood flows", *ESAIM: Mathematical Modelling and Numerical Analysis* 37(4) (2003), 631–647,
  <https://doi.org/10.1051/m2an:2003049>; published version: Section 2.1, problems (1)–(2); Section 3.1, the reduced model (15);
  Section 4.1, the steps (17)–(21); Section 4.3 and Section 4.4, the algorithm, steps 1–4 with step 3.1 (i)–(iv),
  pp. 636–640.
