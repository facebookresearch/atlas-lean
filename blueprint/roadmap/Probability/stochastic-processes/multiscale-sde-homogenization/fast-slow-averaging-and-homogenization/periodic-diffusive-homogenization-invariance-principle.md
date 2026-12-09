# Periodic diffusive homogenization invariance principle

Under smooth periodic coefficients, uniform ellipticity of the fast generator, and the centering condition, the slow process $X^\varepsilon$ converges weakly in $C([0, T], \mathbb{R}^m)$ to the homogenized diffusion with drift $\bar{b}$ and diffusion tensor $D_{\mathrm{eff}}$.

Consider the centered diffusive-scale fast–slow diffusion system $(X^\varepsilon_t, Y^\varepsilon_t)$ on $\mathbb{R}^m \times \mathbb{T}^n$ with $X^\varepsilon_0 = x_0$, smooth bounded $1$-periodic-in-$y$ coefficients having bounded derivatives of all orders, cross-covariation matrix $R$ (including the single-process periodic diffusion $dX^\varepsilon_t = \varepsilon^{-1} b(X^\varepsilon_t/\varepsilon)\,dt + \sigma(X^\varepsilon_t/\varepsilon)\,dW_t$ on $\mathbb{R}^d$ with $Y^\varepsilon_t = X^\varepsilon_t/\varepsilon \bmod \mathbb{Z}^d$, $V_t = W_t$, $R = I_d$), uniformly elliptic fast diffusion covariance $\tau\tau^\top(x, y) \ge \lambda I_n$ ($\lambda > 0$), and unique smooth mean-zero periodic corrector $\chi(x, y)$ solving $-\mathcal{L}_0^x \chi = f_0$. Assume that the resulting effective drift $\bar{b} : \mathbb{R}^m \to \mathbb{R}^m$ and a square root $\bar{\sigma} : \mathbb{R}^m \to \mathbb{R}^{m \times m}$ satisfying $\bar{\sigma}(x)\bar{\sigma}(x)^\top = 2 D_{\mathrm{eff}}(x)$ are globally Lipschitz on $\mathbb{R}^m$.

**Theorem (Periodic diffusive homogenization).** For every finite horizon $T > 0$, as $\varepsilon \downarrow 0$ the law of $(X^\varepsilon_t)_{t \in [0, T]}$ converges weakly in $C([0, T], \mathbb{R}^m)$ to the law of the unique strong solution $(\bar{X}_t)_{t \in [0, T]}$ of the homogenized stochastic differential equation

$$
d\bar{X}_t = \bar{b}(\bar{X}_t)\, dt + \bar{\sigma}(\bar{X}_t)\, d\bar{W}_t, \qquad \bar{X}_0 = x_0,
$$

whose infinitesimal generator is $\bar{\mathcal{L}} = \bar{b}(x) \cdot \nabla_x + D_{\mathrm{eff}}(x) : \nabla_x^2$. In the single-process periodic-environment case ($f_1 = g_1 = 0$, $x$-independent coefficients), $\bar{b} \equiv 0$, $D_{\mathrm{eff}}$ is constant, and $\bar{X}_t = x_0 + \sqrt{2 D_{\mathrm{eff}}}\,\bar{W}_t$.

The proof applies Itô's formula to the corrected process $X^\varepsilon_t + \varepsilon \chi(X^\varepsilon_t, Y^\varepsilon_t)$, cancelling the singular $O(\varepsilon^{-1})$ drift via $-\mathcal{L}_0^x \chi = f_0$, establishing tightness in $C([0, T], \mathbb{R}^m)$ of the $O(1)$ martingale and bounded-variation remainders, and identifying the limit martingale problem by ergodic averaging over the fast torus coordinate.

## Depends on

- [Effective drift and homogenized diffusion tensor](effective-drift-and-homogenized-diffusion-tensor.md)
- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Tightness plus finite-dimensional convergence gives weak convergence](../../../convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/tendsto-continuous-path-of-tight-of-fins.md)

## Proof depends on

- [Effective drift and homogenized diffusion tensor](effective-drift-and-homogenized-diffusion-tensor.md)
- [Multidimensional Itô formula and covariation](../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)
- [Tightness plus finite-dimensional convergence gives weak convergence](../../../convergence-of-measures/weak-convergence-in-the-space-of-continuous-func/tendsto-continuous-path-of-tight-of-fins.md)
- [Martingale CLT under the Lindeberg condition](../../../central-limit-theorems/mcleish-s-martingale-central-limit-theorem/tendsto-in-distribution-martingale-linde.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 18, Theorem 18.1 and Chapter 13, Section 13.6, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- A. Bensoussan, J.-L. Lions, and G. Papanicolaou, *Asymptotic Analysis for Periodic Structures*, AMS Chelsea Publishing (2011), Chapter 3, Section 3.4, Theorem 3.4.1, [AMS](https://doi.org/10.1090/chel/374).
