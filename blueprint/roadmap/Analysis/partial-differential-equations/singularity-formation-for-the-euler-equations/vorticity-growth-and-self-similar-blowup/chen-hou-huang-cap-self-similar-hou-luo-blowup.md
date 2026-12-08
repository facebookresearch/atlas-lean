# Chen–Hou–Huang computer-assisted self-similar blow-up of the Hou–Luo model

Using a computer-assisted approximate self-similar profile and rigorous weighted $L^2$ stability estimates in dynamic rescaling variables, Chen, Hou, and Huang proved asymptotically self-similar finite-time blow-up from smooth initial data with compactly supported $(\omega_0, \partial_x \theta_0)$ for the 1D Hou–Luo boundary model of 3D Euler.

**Theorem (Chen–Hou–Huang, Theorem 1).** Consider the one-dimensional Hou–Luo boundary model of axisymmetric 3D Euler on $\mathbb{R}$:

$$
\partial_t \omega + u \partial_x \omega = \partial_x \theta, \qquad \partial_t \theta + u \partial_x \theta = 0, \qquad \partial_x u = H \omega,
$$

where $H$ is the Hilbert transform on $\mathbb{R}$. There exists a family of smooth initial data $(\theta_0, \omega_0)$ with $\theta_{0,x}, \omega_0 \in C_c^\infty(\mathbb{R})$ (odd $\omega_0$, even $\theta_0$) such that the unique local smooth solution develops a focusing asymptotically self-similar singularity at a finite time $T \in (0, \infty)$:

1. **Unique self-similar profile and verified scaling exponent:** The rescaled solution converges to a self-similar blow-up profile $(\theta_\infty, \omega_\infty)$ that is unique within a small weighted-energy ball, with associated scaling exponents $c_{l,\infty}, c_{\omega,\infty}$ satisfying $|\lambda - 2.99870| \le 6 \times 10^{-5}$ where $\lambda := c_{l,\infty} |c_{\omega,\infty}|^{-1}$.
2. **Sharp Hölder blow-up threshold:** Defining $\gamma := (\lambda - 2)/\lambda$, the $C^\gamma$ norm of $\theta$ remains uniformly bounded up to the blow-up time $T$, while the $C^\beta$ norm of $\theta$ blows up as $t \uparrow T$ for every $\beta \in (\gamma, 1]$.

## Depends on

- [Computer-assisted enclosure of self-similar fluid blow-up profiles](../../../fixed-point-theory/radii-polynomial-and-pde-cap/verified-self-similar-profile-enclosure-cap.md)
- [Nonlinear stability bootstrap to finite-time self-similar PDE blow-up](../../../fixed-point-theory/radii-polynomial-and-pde-cap/cap-nonlinear-stability-to-finite-time-blowup-bootstrap.md)

## Proof depends on

- [Computer-assisted enclosure of self-similar fluid blow-up profiles](../../../fixed-point-theory/radii-polynomial-and-pde-cap/verified-self-similar-profile-enclosure-cap.md)
- [Nonlinear stability bootstrap to finite-time self-similar PDE blow-up](../../../fixed-point-theory/radii-polynomial-and-pde-cap/cap-nonlinear-stability-to-finite-time-blowup-bootstrap.md)

## Expansion

A complete expansion splits this theorem into: (1) construction of the semi-analytic plus compactly supported numerical approximate self-similar profile $(\bar{\omega}, \bar{\theta}_x)$ with interval-arithmetic verified $L^2$-weighted residual; (2) interval-verified sharp pointwise bounds on $\bar{c}_l x + \bar{u}(x) \ge 0.49 x$ ($x \ge 0$) and singular weights extracting local damping; (3) rigorous Hilbert-transform commutator and nonlocal cancellation inequalities closing coercivity of the linearized operator; and (4) nonlinear weighted-energy bootstrap and contraction in dynamic rescaling variables proving uniqueness of $(\theta_\infty, \omega_\infty)$, the bound $|\lambda - 2.99870| \le 6 \times 10^{-5}$, and finite-time blow-up.

## Sources

- J. Chen, T. Y. Hou, and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations*, Ann. PDE 8(2) (2022), Article 24, Theorems 1–2, [DOI:10.1007/s40818-022-00140-7](https://doi.org/10.1007/s40818-022-00140-7).
