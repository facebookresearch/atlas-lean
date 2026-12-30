# Circle drift from sliding-interval Dirichlet responses

On an oriented circle of known length $L$, let $a,b$ be real smooth periodic coefficients, $a>0$. Fix a known $0<r<L/2$. For each labeled center $x$, solve $au''+bu'=0$ on the lifted interval $[x-r,x+r]$ with left value zero and right value one, and observe only the midpoint value $P(x)=u(x)$. The experiment moves the interval, not the observation point within one fixed interval. No times or additional response profiles are measured.

If $r/L$ is irrational, $P$ uniquely determines $g=b/a$. It never determines $a$: all generators with the same $g$ are $a(\partial^2+g\partial)$ with arbitrary smooth positive $a$. This uniqueness holds for every irrational $r/L$, with no condition on how closely it is approximated by rationals. At a rational fraction $r/L=m_0/q$ in lowest terms the compatible ratios are parametrized instead by smooth periodic functions on the shorter circle of length $L/q$; when $g$ has mean zero there is an additional resonance in inversion of the interval integral $\varphi\mapsto\int_x^{x+r}\varphi(y)\,dy$, which annihilates every smooth mean-zero function of period $L/q$. No finite list of rational radius fractions suffices for all smooth coefficients, even if the mean of $g$ is prescribed.

There is an exact linearized stability criterion. Set $d=\log((1-P)/P)$ and $\xi_n=2\pi n/L$; write $h_n=L^{-1}\int_0^Lh(x)e^{-i\xi_nx}\,dx$ for the Fourier coefficients of a periodic function $h$ and $\|h\|_{H^s}^2=\sum_{n\in\mathbb Z}(1+\xi_n^2)^s|h_n|^2$. For an irrational fraction the inverse of the linearization $g\mapsto d$ at $g=0$ obeys an estimate $\|\delta g\|_{H^s}\le C\|\delta d\|_{H^{s+\ell}}$ on trigonometric polynomials, for any fixed real $s,\ell$, if and only if

$$\sup_{n\ge1}\frac{n^{2-\ell}}{\sin^2(\pi n r/L)}<\infty.$$

Thus exact uniqueness does not imply a finite derivative loss in Sobolev norms. The estimate is for the linearization, not a nonlinear stability assertion.

## Depends on

- [Regular Sturm–Liouville equation](regular-equation.md)

## Proof depends on

- [Fourier coefficients determine a continuous function](../../../../harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-of-fourier-coeff-eq.md)
- [Fourier series of a square-integrable function converge in L²](../../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Fejér's theorem: uniform convergence of Cesàro–Fourier means](../../../../harmonic-analysis/fourier-series/summability-kernels/fej-r-kernel-and-fej-r-s-theorem/fejer-uniform-convergence.md)

## Expansion

A good expansion links:

- the solution formula for $u''+gu'=0$ with Dirichlet values $0,1$ on an interval, through the positive scale density $v$ with $v'/v=-g$;
- the normal form $v(y)=e^{ky}f(y)$ with $f$ smooth, positive and periodic and $k$ minus the mean of $g$, and the resulting log-odds identity for $d$;
- the Fourier multiplier of the weighted interval integral $\varphi\mapsto\int_0^re^{kt}\varphi(x+t)\,dt$ and its zeros;
- a continuous periodic function invariant under translation by $r$ is constant when $r/L$ is irrational and has period $L/q$ when $r/L=m_0/q$ in lowest terms;
- the identity $(\partial+k)\int_0^re^{kt}\varphi(x+t)\,dt=e^{kr}\varphi(x+r)-\varphi(x)$ and the inversion of $e^{kr}T-I$ by a finite geometric sum when $T^q=I$ and $k\neq0$;
- a page defining the Sobolev norms $H^s$ on the circle in Fourier form;
- an irrational number with rational approximations $p/q$ closer than every fixed power $q^{-N}$ (a Liouville number).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=249), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 6.A, (6.A.1)–(6.A.3), printed p. 239, for the linear second-order equation, fundamental solutions and Wronskian; (6.A.12)–(6.A.14), printed pp. 240–241, for the two-endpoint conditions and the determinant criterion for unique solvability of the homogeneous equation with prescribed Dirichlet values.
- The main result is derived here.
