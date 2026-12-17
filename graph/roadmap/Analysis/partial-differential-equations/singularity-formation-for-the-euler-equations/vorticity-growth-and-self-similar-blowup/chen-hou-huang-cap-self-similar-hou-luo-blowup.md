# Chen–Hou–Huang computer-assisted self-similar blow-up of the Hou–Luo model

Using a computer-assisted approximate self-similar profile and rigorous weighted $L^2$ stability estimates in dynamic rescaling variables, Chen, Hou, and Huang proved asymptotically self-similar finite-time blow-up from smooth initial data with compactly supported $(\omega_0, \partial_x \theta_0)$ for the 1D Hou–Luo boundary model of 3D Euler.

**Theorem (Chen–Hou–Huang, Theorem 1).** Consider the one-dimensional Hou–Luo boundary model of axisymmetric 3D Euler on $\mathbb{R}$:

$$
\partial_t \omega + u \partial_x \omega = \partial_x \theta, \qquad \partial_t \theta + u \partial_x \theta = 0, \qquad \partial_x u = H \omega,
$$

where $H$ is the Hilbert transform on $\mathbb{R}$. There exists a family of smooth initial data $(\theta_0, \omega_0)$ with $\theta_{0,x}, \omega_0 \in C_c^\infty(\mathbb{R})$ (odd $\omega_0$, even $\theta_0$) such that the local smooth solution, unique with velocity fixed by $u(t,0)=0$ in the odd-vorticity/even-density class, develops a focusing asymptotically self-similar singularity at a finite time $T \in (0, \infty)$:

1. **Unique self-similar profile and verified scaling exponent:** The rescaled solution converges to a self-similar blow-up profile $(\theta_\infty, \omega_\infty)$ that is unique within a small weighted-energy ball, with associated scaling exponents $c_{l,\infty}, c_{\omega,\infty}$ satisfying $|\lambda - 2.99870| \le 6 \times 10^{-5}$ where $\lambda := c_{l,\infty} |c_{\omega,\infty}|^{-1}$.
2. **Sharp Hölder blow-up threshold:** Defining $\gamma := (\lambda - 2)/\lambda$, the $C^\gamma$ norm of $\theta$ remains uniformly bounded up to the blow-up time $T$, while the $C^\beta$ norm of $\theta$ blows up as $t \uparrow T$ for every $\beta \in (\gamma, 1]$.

## Depends on

None.

## Proof depends on


- [Dynamic-rescaling nonlinear stability and blow-up theorem for the Hou–Luo model](../../../fixed-point-theory/radii-polynomial-and-pde-cap/cap-nonlinear-stability-to-finite-time-blowup-bootstrap.md)
- [Stationary residual of a rescaled Hou–Luo profile](../../../fixed-point-theory/radii-polynomial-and-pde-cap/hou-luo-stationary-profile-residual.md)
- [Singular weight pair for the Hou–Luo perturbation energy](hou-luo-singular-weight-pair.md)
- [Local weighted-energy identity for the Hou–Luo density derivative](hou-luo-density-local-energy-identity.md)
- [Centered Hilbert-transform identity for odd vorticity](hou-luo-hilbert-centering.md)

## Expansion

1. Construct the approximate profile $(\bar\omega,\bar\theta_x)$ by combining a semi-analytic tail with a compactly supported numerical correction, and certify its residual in the weighted $L^2$ norm by interval arithmetic. The stationary residual page defines the errors to be bounded.
2. Certify $\bar c_l x+\bar u(x)\ge 0.49x$ for every $x\ge 0$, and prove the local damping inequalities for the verified profile and chosen singular weights. The weight and density energy pages give the weight formulas and the local density coefficient, but not its quantitative bound or the corresponding vorticity damping estimate.
3. Prove the quantitative weighted Hilbert-transform commutator bounds and the remaining nonlocal cancellation inequalities that close linear stability. The centered Hilbert-transform identity gives the exact cancellation at the origin but no weighted norm bound.
4. Establish the model-specific weighted nonlinear energy estimates and contraction in dynamic rescaling variables. Use them to prove convergence and uniqueness of $(\theta_\infty,\omega_\infty)$ in the small energy ball, the bound $|\lambda-2.99870|\le 6\times10^{-5}$, and finite-time blow-up in physical time. The sharp Hölder threshold also requires estimates for the physical density.

## Sources

- J. Chen, T. Y. Hou, and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations*, Ann. PDE 8 (2022), Article 24, Theorems 1–2, [DOI:10.1007/s40818-022-00140-7](https://doi.org/10.1007/s40818-022-00140-7) (author copy: [arXiv:2106.05422](https://arxiv.org/abs/2106.05422)).
