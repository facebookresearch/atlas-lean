# Planar Hopf normal form and first Lyapunov coefficient

For a smooth planar ODE family $\dot{x} = F(x, \mu)$ having an equilibrium at $x = 0$ with simple conjugate eigenvalues $\alpha(\mu) \pm i\omega(\mu)$ crossing the imaginary axis at $\alpha(0) = 0$, $\omega_0 = \omega(0) > 0$, the Poincaré normal form removes nonresonant quadratic and cubic terms and defines the first Lyapunov coefficient $\ell_1(0)$.

## Definition

Let $F \in C^5(U, \mathbb{R}^2)$ on an open neighborhood $U \subseteq \mathbb{R}^2 \times \mathbb{R}$ of $(0, 0)$ satisfy $F(0, \mu) = 0$, and suppose $D_x F(0, \mu)$ has complex eigenvalues $\lambda(\mu) = \alpha(\mu) + i\omega(\mu)$ and $\overline{\lambda(\mu)}$ with $\alpha(0) = 0$ and $\omega_0 = \omega(0) > 0$. Choosing a $\mu$-dependent complex eigenbasis $z \in \mathbb{C}$ in which the linear part is $\lambda(\mu) z$, the system takes the complex form

$$
\dot{z} = \lambda(\mu) z + \sum_{2 \le j+k \le 3} \frac{1}{j!\,k!} g_{jk}(\mu) z^j \bar{z}^k + O(|z|^4).
$$

For $|\mu|$ sufficiently small, a smooth invertible near-identity coordinate change $w = z + h_2(z, \bar{z}, \mu) + h_3(z, \bar{z}, \mu)$ (homogeneous of degrees $2$ and $3$) transforms the equation into the **Poincaré–Andronov–Hopf normal form**

$$
\dot{w} = \lambda(\mu) w + c_1(\mu) w |w|^2 + O(|w|^4).
$$

At $\mu = 0$, the resonant cubic coefficient is

$$
c_1(0) = \frac{g_{20}(0) g_{11}(0)}{2\omega_0} i - \frac{|g_{11}(0)|^2}{\omega_0} i - \frac{|g_{02}(0)|^2}{6\omega_0} i + \frac{g_{21}(0)}{2},
$$

and the **first Lyapunov coefficient** is defined by

$$
\ell_1(0) = \frac{1}{\omega_0} \operatorname{Re} c_1(0) = \frac{1}{2\omega_0^2} \operatorname{Re}\bigl(i\, g_{20}(0) g_{11}(0) + \omega_0 g_{21}(0)\bigr).
$$

Its sign is invariant under invertible linear coordinate changes and positive time rescalings.

## Expansion

Statement prerequisites:

- [Complex eigenvalues of a real linear map](../stable-manifold-theorem/complex-eigenvalues.md)

Proof prerequisites:

- [Complex eigenvalues of a real linear map](../stable-manifold-theorem/complex-eigenvalues.md)

## Sources

- Yu. A. Kuznetsov, [*Elements of Applied Bifurcation Theory*](https://doi.org/10.1007/978-1-4757-3978-7), 3rd ed., Springer, 2004, Section 3.5, Lemma 3.6 and Equations (3.18)–(3.20) (normal form and first Lyapunov coefficient).
- J. Guckenheimer and P. Holmes, [*Nonlinear Oscillations, Dynamical Systems, and Bifurcations of Vector Fields*](https://doi.org/10.1007/978-1-4612-1140-2), Springer, 1983, Section 3.4, Equations (3.4.11) and (3.4.25).
