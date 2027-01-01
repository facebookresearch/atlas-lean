# Resonant triads in the averaged shallow-water equation

Fix $F>0$ and use the [periodic normal modes](periodic-shallow-water-normal-modes.md) of the fast operator $L$. For a velocity and height perturbation $U=(v,h)$ on $\mathbb T^2=(\mathbb R/2\pi\mathbb Z)^2$, the nonlinear term is

$$
B(U,U)=\big((v\cdot\nabla)v,\;\nabla\cdot(hv)\big).
$$

Let $A$ be a smooth real three-component field on this torus and an interval of advective times $t$. Suppose it solves the averaged equation

$$
\partial_t A+\lim_{S\to\infty}\frac1S\int_0^S
 e^{sL}B(e^{-sL}A,e^{-sL}A)\,ds=0,
$$

where $s$ is fast time. Take the limit at fixed $t$ in each spatial Fourier coefficient, keeping $A(\cdot,t)$ fixed inside the average. Label a mode by its wavevector $k\in\mathbb Z^2$ and branch $\alpha\in\{0,1,-1\}$, with frequency $\omega_\alpha(k)$.

**Selection rule.** Write $a_{k,\alpha}(t)$ for the amplitude of mode $(k,\alpha)$ in $A$. Two input modes $(k_1,\alpha_1)$ and $(k_2,\alpha_2)$ can contribute a nonzero quadratic term to $d a_{k,\alpha}/dt$ only if

$$
k=k_1+k_2,\qquad
\omega_\alpha(k)=\omega_{\alpha_1}(k_1)+\omega_{\alpha_2}(k_2).
$$

## Depends on

- [Slow and fast modes of periodic rotating shallow water](periodic-shallow-water-normal-modes.md)
- [Nonlinear rotating shallow-water equations](f-plane-and-beta-plane-shallow-water-equations.md)

## Proof depends on

- [Convolution of finite Fourier coefficients represents pointwise multiplication](../../../Analysis/harmonic-analysis/fourier-series/finite-fourier-polynomials-on-the-two-dimensiona/realize.md) for the spatial truncations.
- [Product rule for differentiated Fourier polynomials](../../../Analysis/harmonic-analysis/fourier-series/finite-fourier-polynomials-on-the-two-dimensiona/derivative-mul.md) for the flux divergence.
- [Periodic integration by parts](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md) and the [coefficient bound](../../../Analysis/harmonic-analysis/fourier-series/absolutely-convergent-fourier-series/norm-fourier-coeff-on-le-of-bound.md) applied coordinatewise to estimate the Fourier coefficients of $A(\cdot,t)$ using $(1-\Delta)^2$.
- [Absolute convergence of the binary lattice sum](../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/positive-definite-form-lattice-sums.md) for the differentiated convolution majorant. For fixed $t,k$ and inputs $p,q=k-p$ in $\mathbb Z^2$, the required bound, uniform in $s$, is a constant independent of $p$ and $s$ times $(1+|p|+|q|)(1+|p|^2)^{-2}(1+|q|^2)^{-2}$, summed over $p$.
- [Weierstrass M-test](../../../Analysis/sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/tendsto-uniformly-on-tsum-nat.md) for uniform control of the tails under time averaging.
- [Interchange of limits and derivatives](../../../Analysis/real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md) to identify the spatial derivatives of the Fourier limit before averaging.
- [Dominated convergence](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md) for passing the fast-time limit through the sum at a fixed output mode.

## Remarks

The source's claims beyond the statement above. Majda and Embid describe the fast part of the averaged evolution separately for each frequency branch and each fixed radius $|k|$. In their modal normalization, the vector of fast amplitudes on each such shell satisfies a linear system whose matrix is skew-Hermitian and depends on the quasigeostrophic flow (§1.1, p. 160, (21)–(22)).

## Sources

- A. J. Majda and P. Embid, [*Averaging over Fast Gravity Waves for Geophysical Flows with Unbalanced Initial Data*](https://math.nyu.edu/inmemoriam/majda/pdfFiles/TheorCompFluidDyn%201998%20Majda%20Embid.pdf), Theoretical and Computational Fluid Dynamics 11 (1998), §1.1. For any fixed $F>0$, (8)–(11), p. 158, give the scaling and $B$; (12) and (16)–(19), p. 159, give the frequencies, averaged dynamics and necessary resonance conditions. Here $A$ denotes the authors' $\bar u$ and $a_{k,\alpha}$ their $\sigma_k^{(\alpha)}$. The page takes a smooth profile with both periods $2\pi$ and reads the average coefficientwise. The shell equations and matrix property in the remark are from (21)–(22) and the following sentence, p. 160.
