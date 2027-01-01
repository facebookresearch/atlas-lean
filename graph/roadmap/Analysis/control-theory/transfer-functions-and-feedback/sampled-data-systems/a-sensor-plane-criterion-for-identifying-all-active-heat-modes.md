# A sensor-plane criterion for identifying all active heat modes

On the labeled circle of circumference $2\pi$, let $u_t=\kappa u_{xx}-c u_x$ with unknown constants $\kappa>0$ and $c\in\mathbb R$ and an unknown real initial profile $f\in L^2(dx/(2\pi))$. Use the [Fourier coefficients](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md) and the positive-time solution

$$
a_n=\int_0^{2\pi} f(x)e^{-inx}\,\frac{dx}{2\pi},\qquad
u(t,x)=\sum_{n\in\mathbb Z} a_n e^{-\kappa n^2t-inct}e^{inx}\quad(t>0).
$$

For a known period $\Delta>0$ and a finite list of fixed, labeled positions $(\theta_j)_j$, the only observations are the exact vectors $y_k=(u(k\Delta,\theta_j))_j$ for $k=1,2,\ldots$. There is no time-zero point evaluation or observation of the transition operator. For $n\ge 1$ put

$$
v_n=(e^{in\theta_j})_j,\qquad
V_n=\operatorname{span}_{\mathbb R}\{\operatorname{Re}v_n,\operatorname{Im}v_n\}.
$$

Call $n\ge 1$ active if $a_n\ne 0$. The following are equivalent:

1. Every $V_n$ has real dimension two, and $V_n\cap V_m=\{0\}$ for all distinct positive $n,m$.
2. For every pair of models $(\kappa,c,f)$ and $(\kappa',c',f')$, their records agree if and only if one of the following holds:
    - Both profiles equal the same constant almost everywhere, with no further restriction on either pair of parameters.
    - The profiles are nonconstant and equal almost everywhere, $\kappa=\kappa'$, and $e^{-inc\Delta}=e^{-inc'\Delta}$ for every active $n$.

Under the plane condition a constant record identifies the matching constant profile, while a nonconstant record determines the diffusivity, every Fourier coefficient and the phase of every active frequency, including phases $1$ and $-1$. An empty list of sensors satisfies neither condition.

## Depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)

## Proof depends on

- [Parseval's identity on the circle](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Summability of the Gaussian series](../../../../NumberTheory/modular-forms-q-series/modular-forms/epstein-zeta-kronecker-limit-formulas-eta-function/epstein-zeta-function-of-a-binary-form/summable-exp-neg-mul-sq.md)
- [Closed form of a finite geometric sum](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/geom-sum-eq.md)
- [Uniqueness of Fourier coefficients in L²](../../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)

## Expansion

Separate the comparison of the slowest remaining decay rates from recovery within each real plane. The converse must account for both a hidden mode and a collision between visible modes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026), §6.1.1, (6.1.1) and (6.1.4)–(6.1.5), printed p. 209 (not read; unverified), for the heat equation and separated decay factor, and §6.1.3(c) and §6.1.4, (6.1.21), printed p. 212 (not read; unverified), for periodic boundary conditions and the constant mode. The exercise immediately after (6.1.4), printed p. 209 (not read; unverified), concerns the separated time equation.
- Uniform drift is a model assumption. The time factor with drift and the identification criterion are derived here.
