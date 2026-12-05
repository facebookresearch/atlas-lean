# Kelvin's circulation theorem

In an inviscid fluid of constant density moved by a conservative body force, the circulation around a closed curve that moves with the fluid does not change in time.

Let $U \subseteq \mathbb R^3$ be open, $J \subseteq \mathbb R$ an open interval and $\rho > 0$ a constant. Let $v \in C^1(U\times J;\mathbb R^3)$, $p \in C^1(U\times J)$ and $\Phi \in C^1(U\times J)$ satisfy the Euler equations

$$\frac{\partial v}{\partial t} + (v\cdot\nabla)v = -\frac{\nabla p}{\rho} - \nabla\Phi, \qquad \nabla\cdot v = 0 \qquad \text{on } U\times J .$$

Fix $t_0 \in J$ and write $X(t, a)$ for the particle path through $a$, the solution of $\partial_t X(t, a) = v(X(t, a), t)$ with $X(t_0, a) = a$. Let $\gamma : [0, 1] \to U$ be a closed piecewise $C^1$ curve, $\gamma(0) = \gamma(1)$, and let $I \subseteq J$ be an interval containing $t_0$ such that $X(t, \gamma(s))$ is defined and lies in $U$ for all $t \in I$ and $s \in [0, 1]$. The material curve at time $t$ is $C(t) = X(t, \cdot)\circ\gamma$, and its circulation is

$$\Gamma(t) = \oint_{C(t)} v(x, t)\cdot dx = \int_0^1 v\big(C(t)(s), t\big)\cdot \frac{\partial}{\partial s}C(t)(s)\, ds .$$

Then $\Gamma$ is constant on $I$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiate under the integral sign. The first term carries the material acceleration $\partial_t v + (v\cdot\nabla)v$ along the curve; by the Euler equation it is the gradient of $-(p/\rho + \Phi)$, whose integral around a closed curve vanishes. The second term comes from the stretching of the line element, $\partial_t\,\partial_s C = (\partial_s C\cdot\nabla)v$, and equals $\oint_{C(t)} \nabla(\tfrac12|v|^2)\cdot dx = 0$. For an oriented spanning surface contained in the fluid domain, Stokes' theorem identifies circulation with the flux of the vorticity $\omega = \nabla\times v$ through that surface, so a vortex tube keeps its strength as it moves, and zero initial vorticity is preserved along the trajectories of fluid particles that remain in the domain of the smooth flow. This makes no assertion about fluid subsequently entering through a boundary. [The vorticity equation of an ideal incompressible fluid](vorticity-equation-of-an-ideal-incompressible-fluid.md) is the local form of the same conservation law.

## Sources

- D. Tong, *Fluid Mechanics*, University of Cambridge lecture notes, Section 2.2.2, "Kelvin's Circulation Theorem", from p. 29, with the Euler equation (2.6) of Section 2.1; [lecture notes (PDF)](https://www.damtp.cam.ac.uk/user/tong/fluids/fluids.pdf). Published as D. Tong, *Fluid Mechanics*, Lectures on Theoretical Physics, Volume 4, Cambridge University Press.
