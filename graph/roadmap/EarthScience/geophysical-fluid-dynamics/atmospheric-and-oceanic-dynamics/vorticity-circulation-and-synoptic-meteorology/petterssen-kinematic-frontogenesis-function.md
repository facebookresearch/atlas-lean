# Petterssen kinematic horizontal frontogenesis function

For horizontal flow that conserves potential temperature, the rate of change of $\lvert\nabla\theta\rvert$ following the flow is $\tfrac12\lvert\nabla\theta\rvert(\mathcal{D}\cos2\beta - \delta)$, where $\mathcal{D}$ is the total deformation, $\beta$ the angle from the dilatation axis to the isentropes and $\delta$ the divergence.

Let $U \subseteq \mathbb{R}^2$ be open, let the horizontal velocity $(u, v)$ be $C^1$ and $\theta$ be $C^2$ on $U \times J$ for an open interval $J$, and suppose $\theta_t + u\theta_x + v\theta_y = 0$ (adiabatic flow with vertical advection neglected). Define the divergence $\delta = u_x + v_y$, the stretching and shearing deformations $E_1 = u_x - v_y$ and $E_2 = v_x + u_y$, and the total deformation $\mathcal{D} = \sqrt{E_1^2 + E_2^2}$. Where $\mathcal{D} > 0$, the axis of dilatation makes angle $\phi_d$ with the $x$-axis, where $(\cos2\phi_d, \sin2\phi_d) = (E_1, E_2)/\mathcal{D}$, and $\beta$ is the angle from that axis to the tangent of the isentrope, defined modulo $\pi$. Then at every point where $\nabla\theta \ne 0$ the **Petterssen frontogenesis function** satisfies

$$
\mathcal{F} = \frac{D\lvert\nabla\theta\rvert}{Dt} = \frac12\lvert\nabla\theta\rvert\left(\mathcal{D}\cos2\beta - \delta\right).
$$

Where $\mathcal{D} = 0$ the formula holds with the deformation term omitted. Vorticity does not contribute. The deformation term is positive if and only if the isentropes lie within $45^\circ$ of the dilatation axis ($\cos2\beta > 0$), and the divergence term $-\tfrac12\lvert\nabla\theta\rvert\delta$ is positive under convergence ($\delta < 0$); net frontogenesis ($\mathcal{F} > 0$) occurs if and only if $\mathcal{D}\cos2\beta - \delta > 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating the conservation law gives $D\theta_x/Dt = -u_x\theta_x - v_x\theta_y$ and $D\theta_y/Dt = -u_y\theta_x - v_y\theta_y$. With $\nabla\theta = \lvert\nabla\theta\rvert(\cos\psi, \sin\psi)$, $D\lvert\nabla\theta\rvert/Dt = -\tfrac12\lvert\nabla\theta\rvert(\delta + E_1\cos2\psi + E_2\sin2\psi) = -\tfrac12\lvert\nabla\theta\rvert(\delta + \mathcal{D}\cos2(\psi - \phi_d))$, and the isentrope direction $\psi - \pi/2$ gives $\cos2(\psi - \phi_d) = -\cos2\beta$.

## Sources

- S. Petterssen, Contribution to the theory of frontogenesis, Geofys. Publ. 11 (1936), 1–27
- J. E. Martin, Mid-Latitude Atmospheric Dynamics: A First Course, Wiley (2006), Section 7.2
- J. R. Holton and G. J. Hakim, An Introduction to Dynamic Meteorology, 5th ed., Academic Press (2013), Section 9.2, [DOI:10.1016/C2009-0-63394-8](https://doi.org/10.1016/C2009-0-63394-8)
