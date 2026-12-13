# Bjerknes baroclinic circulation theorem

In an inviscid fluid on a rotating planet, the rate of change of relative circulation around a closed material curve equals the baroclinic solenoid flux through a spanning surface minus twice the rotation rate times the rate of change of the loop's area projected onto the equatorial plane.

Let $(\mathbf{u}, \rho, p)$ be a $C^1$ solution of the inviscid rotating Euler equations on a region $V \subset \mathbb{R}^3$ rotating with constant angular velocity $\boldsymbol{\Omega}$,

$$
\frac{D\mathbf{u}}{Dt} + 2\boldsymbol{\Omega} \times \mathbf{u} = -\frac{1}{\rho}\nabla p - \nabla\Phi,
$$

where $\rho > 0$ and $\Phi \in C^1(V)$ is a conservative geopotential. Let $C(t) \subset V$ be a smooth closed material curve advected by $\mathbf{u}$ and let $S(t) \subset V$ be a piecewise $C^1$ oriented surface with $\partial S(t) = C(t)$. Define the relative circulation $\Gamma(t) = \oint_{C(t)} \mathbf{u} \cdot d\mathbf{l}$ and the signed area $A_e(t) = \iint_{S(t)} (\boldsymbol{\Omega}/|\boldsymbol{\Omega}|) \cdot d\mathbf{S}$ projected onto the plane perpendicular to $\boldsymbol{\Omega}$. Then

$$
\frac{d\Gamma}{dt} = -\oint_{C(t)} \frac{dp}{\rho} - 2|\boldsymbol{\Omega}|\,\frac{dA_e}{dt} = \iint_{S(t)} \frac{\nabla\rho \times \nabla p}{\rho^2} \cdot d\mathbf{S} - 2|\boldsymbol{\Omega}|\,\frac{dA_e}{dt}.
$$

Equivalently, the absolute circulation $\Gamma_a(t) = \Gamma(t) + 2|\boldsymbol{\Omega}| A_e(t)$ satisfies

$$
\frac{d\Gamma_a}{dt} = \iint_{S(t)} \frac{\nabla\rho \times \nabla p}{\rho^2} \cdot d\mathbf{S},
$$

so $\Gamma_a$ is conserved whenever the fluid is barotropic ($\nabla\rho \times \nabla p = \mathbf{0}$ on $S(t)$), reducing to Kelvin's circulation theorem when $\boldsymbol{\Omega} = \mathbf{0}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Bjerknes, *Über einen hydrodynamischen Fundamentalsatz und seine Anwendung besonders auf die Mechanik der Atmosphäre und des Weltmeeres*, Kongl. Svenska Vetenskaps-Akademiens Handlingar 31(4) (1898), 1–35, Sections 1–5.
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), Section 2.2, [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), Section 4.1, [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417).
- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013), Section 4.1, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8).
