# Nyquist k-space sampling and aliasing-free field of view

Uniform Cartesian sampling of the MRI k-space signal recovers a compactly supported spin density without wrap-around aliasing whenever the k-space sampling step does not exceed the reciprocal of the object's spatial field of view.

**Theorem.** Let $\rho \in L^2(\mathbb{R}^2; \mathbb{C})$ be supported in the open rectangle $(-L_x/2, L_x/2) \times (-L_y/2, L_y/2)$ with $L_x, L_y > 0$, and suppose the [MRI k-space signal](mri-k-space-signal-equation.md) $s_{m,n} = \hat{\rho}(m\,\Delta k_x, n\,\Delta k_y)$ is sampled on the infinite Cartesian lattice $\Delta k_x \mathbb{Z} \times \Delta k_y \mathbb{Z}$ with $\Delta k_x, \Delta k_y > 0$. Put $W_x = 1/\Delta k_x$, $W_y = 1/\Delta k_y$, and $Q = [-W_x/2, W_x/2] \times [-W_y/2, W_y/2]$, and define the periodic Fourier synthesis in $L^2(Q)$:

$$\tilde{\rho}(x, y) = \Delta k_x\,\Delta k_y \sum_{(m, n) \in \mathbb{Z}^2} \hat{\rho}(m\,\Delta k_x, n\,\Delta k_y)\,e^{2\pi i (m\,\Delta k_x\,x + n\,\Delta k_y\,y)}.$$

**1. (Periodization and aliasing formula.)** Almost everywhere on $Q$, $\tilde{\rho}$ equals the periodic summation of shifted copies of $\rho$:

$$\tilde{\rho}(x, y) = \sum_{(p, q) \in \mathbb{Z}^2} \rho(x - p W_x,\, y - q W_y).$$

**2. (Nyquist field-of-view criterion.)** Whenever $\Delta k_x \le 1/L_x$ and $\Delta k_y \le 1/L_y$, we have $\tilde{\rho}(x, y) = \rho(x, y)$ almost everywhere on $Q$, yielding exact aliasing-free reconstruction. Conversely, if $\rho$ is real-valued with $\rho \ge 0$ almost everywhere and strictly positive on a positive-measure subset of $\{(x, y) \in \mathbb{R}^2 : |x| > W_x/2\}$, then $\tilde{\rho} > \rho$ on a positive-measure subset of $Q$ (wrap-around aliasing).

**Proof sketch.** Let $\rho_{\mathrm{per}}$ denote the periodized sum on the right-hand side of (1). By the $L^2$ Fourier series expansion of $\rho_{\mathrm{per}}$ over $Q$, unfolding the integral over $Q$ into $\mathbb{R}^2$ by translation invariance gives the $(m, n)$-th Fourier coefficient

$$c_{m,n} = \Delta k_x\,\Delta k_y \int_{\mathbb{R}^2} \rho(x, y)\,e^{-2\pi i(m\Delta k_x x + n\Delta k_y y)}\,dx\,dy = \Delta k_x\,\Delta k_y\,\hat{\rho}(m\Delta k_x, n\Delta k_y).$$

Hence $\tilde{\rho} = \rho_{\mathrm{per}}$ in $L^2(Q)$, proving (1). If $\Delta k_x \le 1/L_x$ and $\Delta k_y \le 1/L_y$, then $L_x \le W_x$ and $L_y \le W_y$, so $\operatorname{supp}(\rho) \subset Q$ and only the $(p, q) = (0, 0)$ term is nonzero inside $Q$. For the nonnegative converse, every term in the sum (1) is nonnegative a.e., and any point $(x_0, y_0)$ with $|x_0| > W_x/2$ and $\rho(x_0, y_0) > 0$ shifts by a unique nonzero $(p, q) \in \mathbb{Z}^2$ into $Q$, adding a strictly positive aliasing contribution to $\tilde{\rho} - \rho$ on a positive-measure subset of $Q$.

## Depends on

- [MRI k-space signal equation](mri-k-space-signal-equation.md)
- [Two-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier2.md)

## Proof depends on

- [MRI k-space signal equation](mri-k-space-signal-equation.md)
- [Two-dimensional Fourier transform](../../../Analysis/harmonic-analysis/integral-transforms/radon-transform/fourier2.md)

## Sources

- Z.-P. Liang and P. C. Lauterbur, *Principles of Magnetic Resonance Imaging: A Signal Processing Perspective*, IEEE Press / Wiley (2000), Chapter 5 (Nyquist k-space sampling and aliasing), <https://doi.org/10.1109/9780470545652>.
- C. L. Epstein, *Introduction to the Mathematics of Medical Imaging*, 2nd ed., SIAM (2008), Chapter 8 (sampling and aliasing on compactly supported images), <https://doi.org/10.1137/1.9780898717792>.
