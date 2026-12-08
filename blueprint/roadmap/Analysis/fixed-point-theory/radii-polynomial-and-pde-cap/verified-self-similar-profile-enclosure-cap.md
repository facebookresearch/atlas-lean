# Computer-assisted enclosure of self-similar fluid blow-up profiles

Combining a finite-dimensional numerical self-similar profile approximation with verified residual bounds, linearized operator invertibility or approximate inverse $A$, and quadratic nonlinearity bounds yields a certified Banach-space enclosure of an exact self-similar profile and its scaling exponents.

**Theorem.** Let $X = X_0 \times \mathbb{R}^2$ be a weighted Hilbert or Banach product space of self-similar fluid profiles $U \in X_0$ augmented with scaling parameters $c = (c_l, c_\omega) \in \mathbb{R}^2$, equipped with the product norm $\|(U, c)\|_X := \max(\|U\|_{X_0}, |c|)$, and let $\mathcal{F} : U_{\mathrm{dom}} \subseteq X \to Y$ be a $C^1$ stationary dynamic-rescaling PDE map coupled with normalization constraints pinning spatial and amplitude scaling symmetries. Suppose $(\bar{U}_N, \bar{c}_N) \in U_{\mathrm{dom}}$ is an approximate finite-dimensional profile and $A \in \mathcal{B}(Y, X)$ is an injective approximate inverse to $D\mathcal{F}(\bar{U}_N, \bar{c}_N)$ satisfying:

1. **Certified residual bound:** $\|\mathcal{F}(\bar{U}_N, \bar{c}_N)\|_Y \le \varepsilon_0$ and $\|A \mathcal{F}(\bar{U}_N, \bar{c}_N)\|_X \le Y_0$ (for example, $Y_0 = \|A\|_{\mathcal{B}(Y, X)} \varepsilon_0$, or $Y_0 = c_0^{-1} \varepsilon_0$ when $A = D\mathcal{F}(\bar{U}_N, \bar{c}_N)^{-1}$ is bounded via a certified coercivity gap $c_0 > 0$);
2. **Certified linearized defect:** $\|I_X - A \, D\mathcal{F}(\bar{U}_N, \bar{c}_N)\|_{\mathcal{B}(X)} \le Z_0 < 1$ (with $Z_0 = 0$ in the exact-inverse coercivity / Newton–Kantorovich setting);
3. **Quadratic Lipschitz bound:** $\|A(D\mathcal{F}(W) - D\mathcal{F}(\bar{U}_N, \bar{c}_N))\|_{\mathcal{B}(X)} \le Z_2 r$ for all $W \in \overline{B_r(\bar{U}_N, \bar{c}_N)} \subseteq U_{\mathrm{dom}}$ and $r \in (0, r_*]$;
4. **Strict radii-polynomial inequality:** There exists $r_0 \in (0, r_*]$ such that $Y_0 + (Z_0 - 1) r_0 + Z_2 r_0^2 < 0$.

Then there exists a unique exact stationary self-similar profile $(U_\infty, c_\infty) \in \overline{B_{r_0}(\bar{U}_N, \bar{c}_N)} \subset X$ solving $\mathcal{F}(U_\infty, c_\infty) = 0$, with certified profile and scaling-exponent error bounds

$$
\|U_\infty - \bar{U}_N\|_{X_0} \le r_0, \qquad |c_\infty - \bar{c}_N| \le r_0.
$$

## Depends on

- [Radii polynomial fixed-point enclosure theorem](radii-polynomial-fixed-point-enclosure-theorem.md)
- [Validated spectral Chebyshev truncation error bound for nonlinear PDEs](validated-spectral-chebyshev-truncation-error-bound.md)
- [Computer-assisted coercivity and spectral gap of linearized PDE operators](linearized-operator-coercivity-and-spectral-gap-cap.md)

## Proof depends on

- [Radii polynomial fixed-point enclosure theorem](radii-polynomial-fixed-point-enclosure-theorem.md)
- [Validated spectral Chebyshev truncation error bound for nonlinear PDEs](validated-spectral-chebyshev-truncation-error-bound.md)
- [Computer-assisted coercivity and spectral gap of linearized PDE operators](linearized-operator-coercivity-and-spectral-gap-cap.md)

## Expansion

A complete expansion splits this CAP enclosure framework into: (1) domain decomposition into near-field Chebyshev/spline grids and far-field asymptotic tail regions; (2) interval-arithmetic rigorous quadrature for singular nonlocal kernels (Hilbert and Biot–Savart transforms) with explicit remainder bounds; (3) verification of $Z_0 < 1$ or weighted coercivity $c_0 > 0$ after quotienting translational and scaling symmetries; and (4) application to concrete fluid PDEs such as the Hou–Luo model (Chen–Hou–Huang 2022) and rotating active-scalar patches.

## Sources

- J. Chen, T. Y. Hou, and D. Huang, *Asymptotically self-similar blowup of the Hou–Luo model for the 3D Euler equations*, Ann. PDE 8(2) (2022), Article 24, Sections 2 and 4, [DOI:10.1007/s40818-022-00140-7](https://doi.org/10.1007/s40818-022-00140-7).
- J. B. van den Berg and J.-P. Lessard, *Rigorous numerics in dynamics*, Notices Amer. Math. Soc. 62(9) (2015), 1057–1061, [DOI:10.1090/noti1276](https://doi.org/10.1090/noti1276).
