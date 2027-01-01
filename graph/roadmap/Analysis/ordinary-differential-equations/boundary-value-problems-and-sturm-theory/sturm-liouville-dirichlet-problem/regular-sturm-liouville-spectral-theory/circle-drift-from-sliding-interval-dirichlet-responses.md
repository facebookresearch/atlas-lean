# Circle drift from sliding-interval Dirichlet responses

On an oriented circle of known length $L$, let $a,b$ be real smooth periodic coefficients, $a>0$. Fix a known $0<r<L/2$. For each labeled center $x$, solve $au''+bu'=0$ on the lifted interval $[x-r,x+r]$ with left value zero and right value one, and observe only the midpoint value $P(x)=u(x)$. The experiment moves the interval, not the observation point within one fixed interval. No times or additional response profiles are measured.

If $r/L$ is irrational, $P$ uniquely determines $g=b/a$. It never determines $a$: all generators with the same $g$ are $a(\partial^2+g\partial)$ with arbitrary smooth positive $a$. This uniqueness holds for every irrational $r/L$, with no condition on how closely it is approximated by rationals. At a rational fraction $r/L=m_0/q$ in lowest terms, the observed response determines the mean $-k$ of the ratio. Fix any compatible ratio $g_0=-k-f_0'/f_0$ with smooth positive $L$-periodic $f_0$, put $I_0=\Phi_kf_0$, and write $Tf(x)=f(x+r)$ and $\Phi_kf(x)=\int_0^re^{kt}f(x+t)\,dt$. If $k\ne0$, set $K_0=(e^{kr}T-\mathrm{Id})^{-1}I_0$. The compatible ratios are exactly $-k-f'/f$, where $f=Ef_0+E'K_0>0$ pointwise and $E$ ranges over smooth positive $L/q$-periodic functions satisfying this condition, modulo positive constant factors. If $k=0$, after normalizing the scale by a positive constant, the compatible scale factors are exactly $f=f_0+h>0$ with $h$ smooth, $L/q$-periodic and of zero mean. In particular, for a response from a constant ratio $g_0=-k$, at any mean including zero, the compatible ratios are exactly $-k-h'$ with $h$ an arbitrary smooth real $L/q$-periodic function modulo constants. No finite list of rational radius fractions determines all smooth ratios, even at a prescribed mean.

There is an exact linearized stability criterion. Set $d=\log((1-P)/P)$ and $\xi_n=2\pi n/L$; write $h_n=L^{-1}\int_0^Lh(x)e^{-i\xi_nx}\,dx$ for the Fourier coefficients of a periodic function $h$ and $\|h\|_{H^s}^2=\sum_{n\in\mathbb Z}(1+\xi_n^2)^s|h_n|^2$. For an irrational fraction the inverse of the linearization $g\mapsto d$ at $g=0$ obeys an estimate $\|\delta g\|_{H^s}\le C\|\delta d\|_{H^{s+\ell}}$ on trigonometric polynomials, for any fixed real $s,\ell$, if and only if

$$\sup_{n\ge1}\frac{n^{2-\ell}}{\sin^2(\pi n r/L)}<\infty.$$

Thus exact uniqueness does not imply a finite derivative loss in Sobolev norms. The estimate is for the linearization, not a nonlinear stability assertion.

## Depends on

- [Regular Sturm–Liouville equation](regular-equation.md)

## Proof depends on

- [The scale-function ratio solves the Dirichlet problem](../../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/fixation-prob-solves.md): the scale-function ratio solves the Dirichlet problem for $L_{b,a}u=0$ with values $0$ and $1$ on $[0,1]$.
- [Uniqueness of the scale-function ratio among C² solutions](../../../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/eq-fixation-prob-of-cont-diff-on.md): uniqueness of that solution among $C^2$ solutions.
- [Fourier multiplier of a weighted interval integral on the circle](../../../../harmonic-analysis/fourier-series/fourier-coefficients/fourier-multiplier-of-a-weighted-interval-integral-on-the-circle.md): the multiplier $m_n$ of $\Phi_k$, its zeros, and $(\partial+k)\Phi_k\varphi=e^{kr}\varphi(\cdot+r)-\varphi$.
- [Averages of a periodic function along an irrational rotation](../../../../harmonic-analysis/fourier-series/irrational-rotation-averages/tendsto-average-periodic.md): averages of a continuous periodic function along an irrational rotation tend to its mean.
- [Periodic functions invariant under a rational translation have a shorter period](../../../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/continuous-periodic-functions-invariant-under-a-translation.md): the rational common period $L/q$.
- [Fourier coefficients determine a continuous function](../../../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md): a continuous periodic function is determined by its Fourier coefficients.
- [Parameter derivative of a fixed-interval integral](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): differentiation in a parameter under each fixed integral.
- [Representations by Liouville numbers](../../../../../NumberTheory/diophantine-approximation/transcendence-irrationality/exists-sum-and-product.md): representation of any nonzero real as a sum of Liouville numbers.

## Expansion

- Check the linear second-order equation, its fundamental solutions and the unique solvability of the two-point Dirichlet problem against Victor Ivrii, *Partial Differential Equations*, Appendix 6.A, (6.A.1)–(6.A.3) and (6.A.12)–(6.A.14), pp. 239–241.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=249), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239, for the linear second-order equation, fundamental solutions and Wronskian; (6.A.12)–(6.A.14), printed pp. 240–241, for the two-endpoint conditions and the determinant criterion for unique solvability of the homogeneous equation with prescribed Dirichlet values.
- The main result is derived here.
