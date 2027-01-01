# Slow and fast modes of periodic rotating shallow water

Fix $F>0$. On the horizontal torus $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$, write $z=(x,y)$ and $U=(v,h)$ for a horizontal velocity $v=(v_1,v_2)$ and a scaled height perturbation $h$. In fast time $s$, the linearized system on the $f$-plane reads $\partial_s U+LU=0$, where

$$
L(v,h)=\left((-v_2,v_1)+F^{-1/2}\nabla h,\; F^{-1/2}\nabla\cdot v\right).
$$

For each wavevector $k\in\mathbb Z^2$, including $k=0$, let $L_k$ be the matrix obtained by replacing $\nabla$ by $ik$, where $i^2=-1$. Use the [geostrophic and Poincaré branches](poincare-inertia-gravity-wave-dispersion.md) in these units:

$$
\omega_0(k)=0,\qquad \omega_{\pm1}(k)=\pm\sqrt{1+F^{-1}|k|^2}.
$$

**Normal-mode expansion.** For smooth initial data $U_0:\mathbb T^2\to\mathbb R^3$, choose at each $k$ an eigenbasis $r_{k,\alpha}\in\mathbb C^3$ of $L_k$ with eigenvalues $i\omega_\alpha(k)$, $\alpha\in\{0,1,-1\}$. Write the coefficient of $e^{ik\cdot z}$ in $U_0$ as $\sum_\alpha a_{k,\alpha}r_{k,\alpha}$. The solution at time $s\in\mathbb R$ is

$$
(e^{-sL}U_0)(z)=\sum_{k\in\mathbb Z^2}\sum_{\alpha=0,\pm1}
 e^{i(k\cdot z-\omega_\alpha(k)s)}a_{k,\alpha}r_{k,\alpha}.
$$

Keeping only $\alpha=0$ gives the slow, vortical projection $P_0U_0$. The two other branches carry the fast inertia-gravity waves.

## Depends on

- [Rotating shallow water on the f-plane](f-plane-and-beta-plane-shallow-water-equations.md)
- [Poincaré dispersion and the zero-frequency mode](poincare-inertia-gravity-wave-dispersion.md)

## Proof depends on

- [Spectral theorem for normal matrices](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-normal-matrices/exists-unitary-diagonal-of-is-star-norma.md) for the orthogonal mode projections of the skew-Hermitian matrix $L_k$.
- [Periodic integration by parts](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md) in each coordinate and the [Fourier coefficient bound](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/norm-fourier-coeff-on-le-of-bound.md) for the weighted estimate: for each smooth component $f$ of $U_0$ and integer $m\ge 0$, the required bound is $(1+|k|^2)^m|\widehat f(k)|\le\|(1-\Delta)^m f\|_\infty$, with $\widehat f(k)$ the coefficient of $e^{ik\cdot z}$.
- [Absolute convergence of the binary lattice sum](../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/positive-definite-form-lattice-sums.md) with form $|k|^2$ and exponent $3/2$ for summability with one derivative, treating $k=0$ separately.
- [Fourier reconstruction on the two-torus](../../../Analysis/harmonic-analysis/fourier-series/brezis-gallou-t-inequality-on-the-two-dimensiona/fourier-coefficients-and-the-lowest-shell-witnes/fourier-reconstruction.md), applied to each real component of the initial data.
- [Weierstrass M-test](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md) for the mode sums and their derivatives.
- [Interchange of limits and derivatives](../../../Analysis/real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md) for the real and imaginary parts of the partial sums, one space or time coordinate at a time.

## Sources

- A. J. Majda and P. Embid, [*Averaging over Fast Gravity Waves for Geophysical Flows with Unbalanced Initial Data*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/TheorCompFluidDyn%201998%20Majda%20Embid.pdf), Theoretical and Computational Fluid Dynamics 11 (1998), §1.1. Equations (8)–(11), p. 158, give the operator for fixed $F>0$; $h$ here is the rescaled height $h_{\mathrm{new}}$, with $h_{\mathrm{old}}=F^{-1/2}h_{\mathrm{new}}$. Equations (12), (15) and (17), p. 159, give the three branches and periodic evolution. The page chooses smooth data, periods $2\pi$, fast time $s$ for $\tau$ and coefficients $a_{k,\alpha}$ for $\sigma_k^{(\alpha)}$. The notation $P_0$ names the projection described after (20), p. 160; this expansion uses only the zero branch of (12) to define it.
