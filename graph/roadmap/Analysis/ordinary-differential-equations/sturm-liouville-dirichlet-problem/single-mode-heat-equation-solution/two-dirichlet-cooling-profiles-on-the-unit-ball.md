# Radial Dirichlet heat-mode amplitudes for two initial temperatures in the unit ball

Let $B$ be the open unit ball in $\mathbb R^3$, let $r=|x|$, and consider $u_t=\Delta u$ with zero boundary temperature for $t>0$. For the initial temperatures $g(r)=\cos(\pi r)$ and $g(r)=1-r$, take the initial trace in $L^2(B)$ and classical solutions smooth up to the wall for positive time. In each case the solution is radial and is given by

$$u(r,t)=\sum_{n=1}^\infty b_n\,e^{-(n\pi)^2t}\,\frac{\sin(n\pi r)}{r},\qquad t>0,$$

where the radial factor at $r=0$ means $n\pi$. The amplitudes are

- For $g(r)=\cos(\pi r)$, $b_1=-1/(2\pi)$ and $b_n=2n(-1)^n/[\pi(n^2-1)]$ for $n\ge2$.
- For $g(r)=1-r$, $b_n=4(1-(-1)^n)/(n\pi)^3$ for $n\ge1$.

The cosine datum does not vanish at the wall. In that case the solution is not asserted to be continuous at $r=1,t=0$.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): use the Lebesgue square-integral norm on the ball for the initial trace, not uniform convergence up to the wall.
- [Continuous derivatives up to the boundary](../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): the homogeneous Dirichlet trace and classical regularity are imposed for strictly positive times.

## Proof depends on

- [Green's first identity](../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): for the difference of two solutions, the derivative of half the squared spatial norm is minus the squared gradient norm since the boundary value is zero. Integrating from positive time and taking the initial limit proves uniqueness. Rotations preserve the equation, wall and data, so this also proves radiality.
- [The sine Hilbert basis of $L^2([0, 1])$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): for radial $u$, put $v(r,t)=ru(r,t)$. The identity $r\Delta u=(ru)_{rr}$ gives the interval heat equation for $v$, with $v(0,t)=v(1,t)=0$. Its initial profile is $rg(r)$, so the coefficient multiplying the unnormalized sine is $2\int_0^1 rg(r)\sin(n\pi r)\,dr$. For cosine data use the product-to-sum identity and $\int_0^1r\sin(m\pi r)\,dr=-(-1)^m/(m\pi)$ for nonzero integer $m$. The zero frequency appearing when $n=1$ contributes zero, not a quotient with denominator zero. For $r(1-r)$, two integrations by parts reduce the coefficient to $4\int_0^1\sin(n\pi r)\,dr/(n\pi)^2$, yielding the second formula.
- [Time derivative of a single heat mode](heat-mode-has-deriv-at-t.md): the $n$th Dirichlet sine mode has second derivative $-(n\pi)^2$ times itself, hence its time factor is the displayed exponential. For $t$ bounded away from zero it dominates every frequency power. The identity $\sin(kr)/r=k\int_0^1\cos(krs)\,ds$ gives an even radial extension with bounded derivatives of every fixed order growing only polynomially in $k$. At zero, $u_r(0,t)=0$ and $u_r(r,t)/r\to u_{rr}(0,t)$; thus the Cartesian Hessian is continuous and the equation extends through the center. For the initial trace, the sine coefficients of $v$ are square summable and the heat factors tend individually to one, so $v\to rg$ in $L^2(0,1)$. In spherical coordinates the squared error for $u$ is $4\pi$ times the squared error for $v$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=290), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 8, Problem 4(c)–(d), printed pp. 279–280. Establishing radiality and finding the radial Fourier series are posed as an exercise in Problem 4. The displayed hint on p. 279 reduces the radial Laplacian to an interval second derivative; the separated Dirichlet heat modes and coefficients are §6.1.1, (6.1.1)–(6.1.8), pp. 209–210.
