# Augmented Lagrangian coupling of a fluid with an immersed thin shell

This page defines the variational coupling used in immersogeometric fluid–structure interaction for thin shells, such
as heart valve leaflets, immersed in a fluid discretization that does not conform to them: the no-penetration part of
the velocity constraint is enforced by a scalar Lagrange multiplier on the shell mid-surface, and the whole constraint
is augmented by a penalty.

**Given forms and spaces.** At time $t$ an incompressible fluid with velocity $u_1$ and pressure $p$ occupies
$(\Omega_1)_t \subset \mathbb{R}^d$, $d \in \{2, 3\}$, and a thin shell, represented by its mid-surface $\Gamma_t$
with unit normal $n_2$, moves with velocity $u_2$. The coupling is stated for given fluid and structure problems: a
semilinear form $B_1(\{w, q\}, \{u, p\}; \hat u)$ and a linear functional $F_1(\{w, q\})$ of the fluid, where $\hat u$
is the velocity of the fluid domain, and a semilinear form $B_2(w, u)$ and a linear functional $F_2(w)$ of the shell.
In the source, $B_1$ and $F_1$ are its arbitrary Lagrangian–Eulerian forms (5)–(6) of a Newtonian fluid with dynamic
viscosity $\mu$ and Cauchy stress $\sigma_1 = -p I + 2 \mu \varepsilon(u_1)$, where $I$ is the identity tensor and
$\varepsilon(u_1)=\tfrac12(\nabla u_1+(\nabla u_1)^{\mathsf T})$ is the symmetric velocity gradient. They include a body force $f_1$ and a traction $h_1$ prescribed on the
boundary part $(\Gamma_{1h})_t$ "where the surface tractions are specified", and $B_2$ and $F_2$ are its
Kirchhoff–Love shell forms (52)–(53) for a St. Venant–Kirchhoff material. Let $\mathcal{S}_u$, $\mathcal{S}_p$,
$\mathcal{S}_d$ and $\mathcal{S}_n$ be spaces of fluid velocities on $(\Omega_1)_t$, fluid pressures, shell velocities
on $\Gamma_t$ and scalar fields on $\Gamma_t$, and $\mathcal{V}_u$, $\mathcal{V}_p$, $\mathcal{V}_d$, $\mathcal{V}_n$
the corresponding test spaces, such that fluid velocities and test functions have traces on $\Gamma_t$ and every form
and integral below is defined and finite (a page restriction: the source names such solution and weighting spaces but
does not specify them). Let $\beta \ge 0$ be the penalty parameter.

**Thin-shell coupling.** The coupled problem asks for $u_1 \in \mathcal{S}_u$, $p \in \mathcal{S}_p$, $u_2 \in \mathcal{S}_d$ and a
scalar multiplier field $\lambda_n \in \mathcal{S}_n$ such that, for all $w_1 \in \mathcal{V}_u$, $q \in \mathcal{V}_p$,
$w_2 \in \mathcal{V}_d$ and $\delta \lambda_n \in \mathcal{V}_n$,

$$B_1(\{w_1, q\}, \{u_1, p\}; \hat u) - F_1(\{w_1, q\}) + \int_{\Gamma_t} w_1 \cdot (\lambda_n n_2) \, d\Gamma + \int_{\Gamma_t} w_1 \cdot \beta (u_1 - u_2) \, d\Gamma = 0,$$

$$B_2(w_2, u_2) - F_2(w_2) - \int_{\Gamma_t} w_2 \cdot (\lambda_n n_2) \, d\Gamma - \int_{\Gamma_t} w_2 \cdot \beta (u_1 - u_2) \, d\Gamma = 0,$$

$$\int_{\Gamma_t} \delta \lambda_n \, n_2 \cdot (u_1 - u_2) \, d\Gamma = 0 .$$

## Remarks

Background from the source, not part of the definition.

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

The definition takes these mathematical interfaces as given: the source's arbitrary Lagrangian–Eulerian fluid forms
(5)–(6) with their Newtonian stress, its Kirchhoff–Love shell forms (52)–(53), the solution and test spaces on moving
domains with their traces on the shell mid-surface, and the scalar multiplier space on the mid-surface. A good expansion
states or links each of them.

- Define, for a fluid of density $\rho_1$ with Cauchy stress $\sigma_1=-pI+2\mu\,\varepsilon(u)$, body force $f_1$ and traction $h_1$ prescribed on $(\Gamma_{1h})_t$, the forms $B_1(\{w,q\},\{u,p\};\hat u)=\int_{(\Omega_1)_t}w\cdot\rho_1\bigl(\partial_t u|_{\hat x}+(u-\hat u)\cdot\nabla u\bigr)\,d\Omega+\int_{(\Omega_1)_t}\varepsilon(w):\sigma_1\,d\Omega+\int_{(\Omega_1)_t}q\,\nabla\cdot u\,d\Omega$ and $F_1(\{w,q\})=\int_{(\Omega_1)_t}w\cdot\rho_1f_1\,d\Omega+\int_{(\Gamma_{1h})_t}w\cdot h_1\,d\Gamma$, where $\partial_t(\cdot)|_{\hat x}$ is the time derivative at fixed referential coordinate $\hat x$ of the fluid domain and $\nabla$ is taken in the current configuration (Kamensky et al., 2015, Section 2, equations (5) and (6)).
- Define, for a shell mid-surface with current and reference parametrizations $x(\xi^1,\xi^2)$ and $X(\xi^1,\xi^2)$, the bases $g_\alpha=\partial x/\partial\xi^\alpha$, $g_3=g_1\times g_2/\|g_1\times g_2\|$, $G_\alpha=\partial X/\partial\xi^\alpha$, $G_3=G_1\times G_2/\|G_1\times G_2\|$, the metric coefficients $g_{\alpha\beta}=g_\alpha\cdot g_\beta$ and $G_{\alpha\beta}=G_\alpha\cdot G_\beta$, the curvature coefficients $b_{\alpha\beta}=\partial_\beta g_\alpha\cdot g_3$ and $B_{\alpha\beta}=\partial_\beta G_\alpha\cdot G_3$, the membrane strain $\varepsilon_{\alpha\beta}=\tfrac12(g_{\alpha\beta}-G_{\alpha\beta})$ and the curvature tensor $\kappa_{\alpha\beta}=B_{\alpha\beta}-b_{\alpha\beta}$, for $\alpha,\beta\in\{1,2\}$ (Kamensky et al., 2015, Section 4.5.1, equations (39)–(46), (48) and (49)).
- Define, for a St. Venant–Kirchhoff material with constant elasticity tensor $\mathbb C$ and shell thickness $h_{\mathrm{th}}$, the stress resultants $n^{\alpha\beta}=\mathbb C^{\alpha\beta\gamma\delta}\varepsilon_{\gamma\delta}h_{\mathrm{th}}$ and $m^{\alpha\beta}=\mathbb C^{\alpha\beta\gamma\delta}\kappa_{\gamma\delta}h_{\mathrm{th}}^3/12$ (Kamensky et al., 2015, Section 4.5.2, equations (50) and (51)).
- Define, for a shell of density $\rho_2$ with body force $f$ and surface tractions $h$ on its two faces $\xi^3=\pm h_{\mathrm{th}}/2$, the forms $B_2(w,u)=\int_{\Gamma_t}w\cdot\rho_2h_{\mathrm{th}}\,\partial_tu|_X\,d\Gamma+\int_{\Gamma_0}(n:\delta\varepsilon+m:\delta\kappa)\,d\Gamma$ and $F_2(w)=\int_{\Gamma_t}w\cdot\rho_2h_{\mathrm{th}}f\,d\Gamma+\int_{\Gamma_t}w\cdot h_{\mathrm{net}}\,d\Gamma$, where $\Gamma_0$ and $\Gamma_t$ are the mid-surface in the reference and deformed configurations, $\delta\varepsilon$ and $\delta\kappa$ are the variations of $\varepsilon$ and $\kappa$ in the direction $w$, $\partial_t(\cdot)|_X$ is the time derivative at fixed material coordinates, and $h_{\mathrm{net}}=h(\xi^3=-h_{\mathrm{th}}/2)+h(\xi^3=+h_{\mathrm{th}}/2)$ (Kamensky et al., 2015, Section 4.5.2, equations (52) and (53)).


## Sources

- D. Kamensky, M.-C. Hsu, D. Schillinger, J. A. Evans, A. Aggarwal, Y. Bazilevs, M. S. Sacks and T. J. R. Hughes,
  "An immersogeometric variational framework for fluid–structure interaction: application to bioprosthetic heart
  valves", *Computer Methods in Applied Mechanics and Engineering* 284 (2015), 1005–1053,
  <https://doi.org/10.1016/j.cma.2014.10.040>; accepted author manuscript in PubMed Central
  (<https://pmc.ncbi.nlm.nih.gov/articles/PMC4274080/>); section and equation numbers are those of that manuscript:
  Section 2, the augmented Lagrangian terms (1)–(4), the fluid forms (5)–(6), the Newtonian stress and the traction
  boundaries; Section 4.1, the reduction to a penalty method (26); Section 4.2, the formulation (27)–(29); Section 4.5.2,
  the shell forms (52)–(53). The source attributes the augmented
  Lagrangian framework (1)–(4) to earlier work by Bazilevs and coauthors; its own contribution is the thin-shell
  formulation (27)–(29) and its implementation.
