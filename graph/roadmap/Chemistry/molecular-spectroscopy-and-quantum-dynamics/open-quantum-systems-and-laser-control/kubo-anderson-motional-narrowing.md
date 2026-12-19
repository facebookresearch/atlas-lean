# Kubo-Anderson Stochastic Lineshape and Motional-Narrowing Theorem

For a transition frequency modulated by stationary Gaussian Ornstein-Uhlenbeck noise, the dipole correlation function is an explicit exponential of a second cumulant; the lineshape tends to a Gaussian in the slow-modulation limit and to a narrowed Lorentzian in the fast-modulation limit.

Let $\omega_0\in\mathbb R$, $\Delta>0$, $\tau_c>0$, and let $\delta\omega(t)$, $t\in\mathbb R$, be a real stationary centered Gaussian process with continuous sample paths and covariance $\mathbb E[\delta\omega(t)\delta\omega(s)]=\Delta^2e^{-|t-s|/\tau_c}$ (the stationary Ornstein-Uhlenbeck process). Define the relaxation function and the normalized lineshape

$$
\phi(t)=\mathbb E\Big[\exp\Big(i\int_0^t\delta\omega(s)\,ds\Big)\Big],\qquad I(\omega)=\frac{1}{2\pi}\int_{-\infty}^{\infty}e^{-i(\omega-\omega_0)t}\phi(t)\,dt,
$$

and put $\kappa=\Delta\tau_c$ and $\Gamma=\Delta^2\tau_c$.

**Theorem.** (i) For all real $t$,

$$
\phi(t)=\exp\Big[-\Delta^2\tau_c^2\Big(e^{-|t|/\tau_c}+\frac{|t|}{\tau_c}-1\Big)\Big].
$$

(ii) $\phi$ is real, even, integrable and positive definite, so $I$ is a continuous probability density on $\mathbb R$. (iii) Slow modulation: with $\Delta$ fixed and $\tau_c\to\infty$ (so $\kappa\to\infty$), $\phi(t)\to e^{-\Delta^2t^2/2}$ for every $t$, and the measures $I(\omega)\,d\omega$ converge weakly to the Gaussian law with mean $\omega_0$ and standard deviation $\Delta$. (iv) Fast modulation: with $L_\Gamma(\omega)=\frac{\Gamma}{\pi((\omega-\omega_0)^2+\Gamma^2)}$, for all $\Delta,\tau_c>0$,

$$
\sup_{\omega\in\mathbb R}\big|I(\omega)-L_\Gamma(\omega)\big|\le\big(e^{\kappa^2}-1\big)\,L_\Gamma(\omega_0),
$$

so as $\kappa\to 0$ the line becomes Lorentzian with half-width at half maximum $\Gamma=\kappa\Delta$, which is much smaller than the static width $\Delta$ (motional narrowing).

## Context

Kubo and Anderson's stochastic theory explains how molecular motion, chemical exchange and solvent fluctuations convert inhomogeneous Gaussian lines into homogeneous Lorentzian lines, and the cumulant formula underlies modern lineshape theory in NMR, infrared and electronic spectroscopy.

## Depends on

None.

## Proof depends on

None.

## Expansion

The integral $X_t=\int_0^t\delta\omega(s)\,ds$ is a centered Gaussian variable, so $\phi(t)=e^{-\frac12\operatorname{Var}X_t}$, and $\frac12\operatorname{Var}X_t=\int_0^{|t|}(|t|-s)\Delta^2e^{-s/\tau_c}\,ds$ evaluates to the stated cumulant. Positive definiteness holds because the increments of $X$ are stationary, so $\sum_{j,k}c_j\bar c_k\phi(t_j-t_k)=\mathbb E\big|\sum_jc_je^{iX_{t_j}}\big|^2\ge 0$, and integrability follows from the linear growth of the exponent; Bochner's theorem then gives a probability density. For (iii) use $x^2/2-x^3/6\le e^{-x}+x-1\le x^2/2$ for $x\ge 0$ and Levy's continuity theorem. For (iv) write $\phi(t)=e^{-\Gamma|t|}e^{\kappa^2(1-e^{-|t|/\tau_c})}$, bound the second factor between $1$ and $e^{\kappa^2}$, and integrate. Prerequisites are Gaussian moment generating functions, Bochner's theorem, Levy's continuity theorem, and Fourier transforms of $e^{-\Gamma|t|}$ and of Gaussians.

## Sources

- [R. Kubo, Note on the Stochastic Theory of Resonance Absorption, J. Phys. Soc. Jpn. 9, 935-944 (1954)](https://doi.org/10.1143/JPSJ.9.935)
- [P. W. Anderson, A Mathematical Model for the Narrowing of Spectral Lines by Exchange or Motion, J. Phys. Soc. Jpn. 9, 316-339 (1954)](https://doi.org/10.1143/JPSJ.9.316)
