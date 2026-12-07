# Small-amplitude equations of the Foucault pendulum

To first order in the swing amplitude, a pendulum on the rotating Earth moves horizontally according to $\ddot x = -\omega_0^2x + 2\Omega_z\dot y$, $\ddot y = -\omega_0^2y - 2\Omega_z\dot x$, where $\Omega_z = \Omega\sin\lambda$ is the local vertical component of the Earth's angular velocity.

**Model.** A point mass hangs from a fixed point on an inextensible massless cable of length $\ell > 0$ at geographic latitude $\lambda \in [-\pi/2, \pi/2]$. In the local frame fixed to the Earth ($x$ east, $y$ north, $z$ up, origin at the equilibrium position), the Earth rotates with constant angular velocity $\boldsymbol\Omega = \Omega(0, \cos\lambda, \sin\lambda)$, $\Omega > 0$. The mass is subject to gravity, cable tension and the inertial forces of the rotating frame, from the [rotating-frame acceleration decomposition](rotating-acceleration-decomposition.md). The centrifugal term is absorbed into the effective gravity $g > 0$, which defines the local vertical. Let $\omega_0 = \sqrt{g/\ell}$.

**Statement.** Suppose that along the motion $|x|, |y| \le \varepsilon\ell$ and $|\dot x|, |\dot y| \le \varepsilon\omega_0\ell$ with $\varepsilon \le 1/2$. Then the vertical displacement is $O(\varepsilon^2\ell)$, the cable tension is $T = mg\big(1 + O(\varepsilon^2) + O(\varepsilon\,\Omega/\omega_0)\big)$, and the horizontal equations of motion are

$$
\ddot x = -\omega_0^2x + 2\Omega\sin\lambda\,\dot y + R_x, \qquad \ddot y = -\omega_0^2y - 2\Omega\sin\lambda\,\dot x + R_y,
$$

with remainders $R_x, R_y = O\big(\varepsilon^3\omega_0^2\ell + \varepsilon^2\Omega\,\omega_0\ell\big)$, uniformly in $\lambda$; the retained terms are of order $\varepsilon\omega_0^2\ell$ and $\varepsilon\,\Omega\,\omega_0\ell$. The horizontal component $\Omega\cos\lambda$ enters only through the vertical Coriolis force and the $\dot z$ terms, which are of higher order. In complex form, $\zeta = x + iy$ satisfies $\ddot\zeta + 2i\Omega\sin\lambda\,\dot\zeta + \omega_0^2\zeta = 0$ to this order.

Threshold cases: at the equator ($\lambda = 0$) the Coriolis coupling of the horizontal equations vanishes; at the poles ($\lambda = \pm\pi/2$) it is $\pm 2\Omega$. Air drag, suspension effects and the amplitude-dependent precession of an elliptical spherical-pendulum orbit are excluded.

## Expansion

In the rotating frame, $m\ddot{\mathbf r} = m\mathbf g + \mathbf T - 2m\boldsymbol\Omega \times \dot{\mathbf r}$ with $\mathbf T = -T\,\mathbf r_{\mathrm{rel}}/\ell$ along the cable. For horizontal velocity, $-2\boldsymbol\Omega \times \dot{\mathbf r}$ has horizontal part $2\Omega\sin\lambda(\dot y, -\dot x)$. The cable constraint gives $z = O((x^2 + y^2)/\ell)$ and $\dot z, \ddot z = O(\varepsilon^2)$ in units of $\omega_0\ell$, $\omega_0^2\ell$; the vertical equation then gives the stated tension, the horizontal tension components are exactly $-Tx/\ell$ and $-Ty/\ell$, and the $\dot z$ part of the Coriolis force contributes $O(\varepsilon^2\Omega\omega_0\ell)$. A formalization fixes the order of the remainder in terms of $\varepsilon$ and $\Omega/\omega_0$.

Statement prerequisites:

- [Algebraic decomposition of the acceleration in a rotating frame](rotating-acceleration-decomposition.md)

Proof prerequisites:

- [Algebraic decomposition of the acceleration in a rotating frame](rotating-acceleration-decomposition.md)

## Sources

- L. Foucault, *Démonstration physique du mouvement de rotation de la Terre au moyen du pendule*, Comptes rendus hebdomadaires des séances de l'Académie des sciences 32, 135–138 (1851).
- R. Fitzpatrick, *Newtonian Dynamics*, lecture notes for PHY 336K, University of Texas at Austin, section ["Foucault Pendulum"](https://farside.ph.utexas.edu/teaching/336k/lectures/node59.html), Eqs. (438)–(445).
