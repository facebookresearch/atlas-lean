# Bjerknes baroclinic circulation theorem

Bjerknes (1898) states that in an inviscid fluid on a rotating planet, the rate of change of relative circulation around a closed material curve equals the baroclinic solenoid flux through a spanning surface minus twice the rotation rate times the rate of change of the loop's area projected onto the equatorial plane.

Let $\boldsymbol{\Omega} \in \mathbb{R}^3$ with $\boldsymbol{\Omega} \neq \mathbf{0}$ be a constant angular velocity, let $V \subseteq \mathbb{R}^3$ be open and $J \subseteq \mathbb{R}$ an open interval, and let $(\mathbf{u}, \rho, p, \Phi)$ be jointly $C^1$ on $V \times J$, with $\rho > 0$, satisfying the inviscid rotating Euler equations

$$
\frac{D\mathbf{u}}{Dt} + 2\boldsymbol{\Omega} \times \mathbf{u} = -\frac{1}{\rho}\nabla p - \nabla\Phi
$$

on $V \times J$, where $\Phi$ is a conservative geopotential. Let $C(t) \subset V$ be a closed $C^1$ material curve advected by $\mathbf{u}$ for $t$ in an open interval $J' \subseteq J$. Define the relative circulation $\Gamma(t) = \oint_{C(t)} \mathbf{u} \cdot d\mathbf{l}$ and the signed area $A_e(t) = \frac{1}{2}\oint_{C(t)} (\boldsymbol{\Omega}/|\boldsymbol{\Omega}|) \cdot (\mathbf{x} \times d\mathbf{l})$ of the projection of $C(t)$ onto the plane perpendicular to $\boldsymbol{\Omega}$. Bjerknes (1898, Sections 1–5), Pedlosky (1987, Section 2.2), Vallis (2017, Section 4.1) and Holton and Hakim (2013, Section 4.1) state that:

1. $\Gamma$ and $A_e$ are $C^1$ on $J'$, and for every $t \in J'$

    $$
    \frac{d\Gamma}{dt} = -\oint_{C(t)} \frac{\nabla p}{\rho} \cdot d\mathbf{l} - 2|\boldsymbol{\Omega}|\,\frac{dA_e}{dt};
    $$

2. if moreover $p(\cdot, t) \in C^2(V)$ and $S \subset V$ is a compact piecewise $C^1$ oriented surface whose oriented boundary is $C(t)$, traversed once, then

    $$
    -\oint_{C(t)} \frac{\nabla p}{\rho} \cdot d\mathbf{l} = \iint_{S} \frac{\nabla\rho \times \nabla p}{\rho^2} \cdot d\mathbf{S},
    $$

    so the absolute circulation $\Gamma_a(t) = \Gamma(t) + 2|\boldsymbol{\Omega}| A_e(t)$ changes at the rate of the solenoid flux through $S$;

3. if the fluid is barotropic, $\rho = F(p)$ on $V \times J$ for a continuous function $F > 0$ on an open interval containing the values of $p$, then $\oint_{C(t)} \rho^{-1}\nabla p \cdot d\mathbf{l} = 0$ for every $t \in J'$ and $\Gamma_a$ is constant on $J'$.

## Remarks

- Vallis (2017, Section 4.1) notes that without rotation the barotropic case reduces to Kelvin's circulation theorem, with the relative circulation conserved.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Bjerknes, *Über einen hydrodynamischen Fundamentalsatz und seine Anwendung besonders auf die Mechanik der Atmosphäre und des Weltmeeres*, Kongl. Svenska Vetenskaps-Akademiens Handlingar 31(4) (1898), 1–35, Sections 1–5 (not read; unverified).
- J. Pedlosky, *Geophysical Fluid Dynamics*, 2nd ed., Springer (1987), [DOI:10.1007/978-1-4612-4650-3](https://doi.org/10.1007/978-1-4612-4650-3), Section 2.2 (not read; unverified).
- G. K. Vallis, *Atmospheric and Oceanic Fluid Dynamics*, 2nd ed., Cambridge University Press (2017), [DOI:10.1017/9781107588417](https://doi.org/10.1017/9781107588417), Section 4.1 (not read; unverified).
- J. R. Holton and G. J. Hakim, *An Introduction to Dynamic Meteorology*, 5th ed., Academic Press (2013), [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8), Section 4.1 (not read; unverified).
