# Augmented Lagrangian coupling of a fluid with an immersed thin shell

This page defines the variational coupling used in immersogeometric fluid–structure interaction for thin shells, such
as heart valve leaflets, immersed in a fluid discretization that does not conform to them: the no-penetration part of
the velocity constraint is enforced by a scalar Lagrange multiplier on the shell mid-surface, and the whole constraint
is augmented by a penalty.

**Subproblems.** At time $t$ an incompressible fluid occupies $(\Omega_1)_t \subset \mathbb{R}^d$, $d \in \{2, 3\}$, with
velocity $u_1$, pressure $p$, density $\rho_1$, Cauchy stress $\sigma_1$, body force $f_1$ and traction $h_1$ on the
Neumann boundary $(\Gamma_{1h})_t$, written in an arbitrary Lagrangian–Eulerian frame with mesh velocity $\hat u$; a
structure with velocity $u_2$, density $\rho_2$, stress $\sigma_2$, body force $f_2$ and traction $h_2$ occupies
$(\Omega_2)_t$. With $\varepsilon(w)$ the symmetric gradient of $w$, the fluid and structure forms are

$$B_1(\{w, q\}, \{u, p\}; \hat u) = \int_{(\Omega_1)_t} w \cdot \rho_1 \Bigl( \frac{\partial u}{\partial t} \Big|_{\hat x} + (u - \hat u) \cdot \nabla u \Bigr) d\Omega + \int_{(\Omega_1)_t} \varepsilon(w) : \sigma_1 \, d\Omega + \int_{(\Omega_1)_t} q \, \nabla \cdot u \, d\Omega,$$

$$F_1(\{w, q\}) = \int_{(\Omega_1)_t} w \cdot \rho_1 f_1 \, d\Omega + \int_{(\Gamma_{1h})_t} w \cdot h_1 \, d\Gamma,$$

$$B_2(w, u) = \int_{(\Omega_2)_t} w \cdot \rho_2 \frac{\partial u}{\partial t} \Big|_X d\Omega + \int_{(\Omega_2)_t} \varepsilon(w) : \sigma_2 \, d\Omega, \qquad F_2(w) = \int_{(\Omega_2)_t} w \cdot \rho_2 f_2 \, d\Omega + \int_{(\Gamma_{2h})_t} w \cdot h_2 \, d\Gamma .$$

**Thin-shell coupling.** Let the structure be a thin shell represented by its mid-surface $\Gamma_t$ with unit normal
$n_2$, and let $\beta > 0$ be a penalty parameter. All fields and test functions are taken admissible: they have the
derivatives and traces the forms use, and every integral is finite (a page restriction; the source does not state the
spaces). The coupled problem asks for $u_1$, $p$, $u_2$ and a scalar multiplier
field $\lambda_n$ on $\Gamma_t$ such that, for all test functions $\{w_1, q\}$, $w_2$ and $\delta \lambda_n$,

$$B_1(\{w_1, q\}, \{u_1, p\}; \hat u) - F_1(\{w_1, q\}) + \int_{\Gamma_t} w_1 \cdot (\lambda_n n_2) \, d\Gamma + \int_{\Gamma_t} w_1 \cdot \beta (u_1 - u_2) \, d\Gamma = 0,$$

$$B_2(w_2, u_2) - F_2(w_2) - \int_{\Gamma_t} w_2 \cdot (\lambda_n n_2) \, d\Gamma - \int_{\Gamma_t} w_2 \cdot \beta (u_1 - u_2) \, d\Gamma = 0,$$

$$\int_{\Gamma_t} \delta \lambda_n \, n_2 \cdot (u_1 - u_2) \, d\Gamma = 0 .$$

The multiplier acts as a normal traction that can balance a pressure jump across the shell without large velocity
differences, while the tangential part of the constraint is enforced by the penalty alone, which lets the flow slip
on the shell. This is the thin-shell form of an augmented Lagrangian framework in which the kinematic constraint
$u_1 = u_2$ on the fluid–structure interface is enforced by adding
$\int \lambda \cdot (u_1 - u_2) \, d\Gamma + \frac{1}{2} \int \beta |u_1 - u_2|^2 \, d\Gamma$ with a vector multiplier
$\lambda$; for a volumetric structure, eliminating $\lambda$ gives Nitsche's method. For a thin shell, the source's
Section 4.1 shows that if the velocity and pressure approximation spaces are continuous through the shell and the velocity
approximation space is continuously differentiable, the consistency and adjoint-consistency terms of that Nitsche
formulation, which depend on the normal vector, cancel between the two sides of the shell; what remains is the penalty
together with the inflow stabilization term, which the source views as a velocity-dependent penalty. The formulation
above is the source's (27)–(29): it omits the consistency and adjoint-consistency terms that eliminating the tangential
part of the multiplier would bring, under the source's stated assumption that they vanish after integration over both
sides of the shell.

## Depends on

## Proof depends on

## Expansion

The definition takes these mathematical interfaces as given: the arbitrary Lagrangian–Eulerian fluid forms on a
moving domain, the structure forms, the admissible velocity, pressure and test spaces on moving domains with their traces
on the shell mid-surface, and the scalar multiplier space on the mid-surface. A good expansion states or links each of
them.

## Sources

- D. Kamensky, M.-C. Hsu, D. Schillinger, J. A. Evans, A. Aggarwal, Y. Bazilevs, M. S. Sacks and T. J. R. Hughes,
  "An immersogeometric variational framework for fluid–structure interaction: application to bioprosthetic heart
  valves", *Computer Methods in Applied Mechanics and Engineering* 284 (2015), 1005–1053,
  <https://doi.org/10.1016/j.cma.2014.10.040>: Section 2, the augmented Lagrangian terms (1)–(4) and the forms
  (5)–(8); Section 4.1, the reduction to a penalty method (26); Section 4.2, the formulation (27)–(29) (author
  manuscript in PubMed Central, read; equation numbers are those of that copy). The source attributes the augmented
  Lagrangian framework (1)–(4) to earlier work by Bazilevs and coauthors; its own contribution is the thin-shell
  formulation (27)–(29) and its implementation.
