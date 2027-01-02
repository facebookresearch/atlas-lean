# Robin cooling of two balls from a radial sine temperature

Let $(R,\alpha)$ be either $(2,2)$ or $(1,1/2)$. In the ball $|x|<R$ in $\mathbb R^3$, consider $u_t=\Delta u$ with $\partial_r u+\alpha u=0$ at $r=R$, where $r=|x|$, and with initial temperature $\sin(\pi r)$. Take the initial trace in $L^2$ of the ball and classical solutions up to the boundary at positive times. Put $h=\alpha-1/R$. For $n=0,1,\ldots$, let $k_n=z_n/R$, where $z_n$ is the unique root of

$$
z\cot z=-Rh,\qquad n\pi<z<(n+1)\pi.
$$

Define $J(s)=R\sin(sR)/s+(\cos(sR)-1)/s^2$ for $s\ne0$ and $J(0)=R^2/2$. The solution is radial and is given for $t>0$ by

$$
u(r,t)=\sum_{n=0}^{\infty} b_n e^{-k_n^2t}\frac{\sin(k_n r)}{r},\qquad
b_n=\frac{J(\pi-k_n)-J(\pi+k_n)}{R-\sin(2k_nR)/(2k_n)}.
$$

At the center the radial factor has value $k_n$. The frequency equation has right side $-3$ for the ball of radius two and $1/2$ for the unit ball.

## Depends on

- [Radial functions on $\mathbb{R}^n$](../../../../function-spaces/radial-sobolev-embedding/is-radial.md): a radial temperature is constant on each sphere about the origin.
- [Continuous derivatives up to the boundary](../../../../potential-theory/green-s-identities-and-green-s-functions/differentiability-up-to-the-boundary.md): at positive time use the continuous derivative from the interior to impose the outward radial boundary condition; the data need not satisfy it at time zero.
- [Laplace–Beltrami operator](../../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): the spatial coordinate Laplacian.
- [Classical time derivative](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/time-deriv.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the initial trace is taken in $L^2$ of the ball.

## Proof depends on

- [Green's first identity](../../../../potential-theory/green-s-identities-and-green-s-functions/first-green-identity.md): for the difference $w$ of solutions, integration by parts gives $\tfrac12\partial_t\int w^2=-\int |\nabla w|^2-\alpha\int_{|x|=R} w^2\le0$, where the first two integrals are over the ball and the last uses surface area. Integrate from a positive time and use the zero initial trace. This proves uniqueness; rotation invariance of the data and equation then forces radiality. Setting $v=ru$ gives $v_t=v_{rr}$, $v(0,t)=0$ and $v_r(R,t)+h v(R,t)=0$.
- [Operators determined by square-integrable kernels](../../../../operator-theory/integral-and-multiplication/square-integrable-kernels/operators-and-kernel-norms.md): the inverse of $-d^2/dr^2$ with those interval conditions has real symmetric kernel $K(r,s)=\min(r,s)-hrs/(1+hR)$. Indeed, differentiating $\int_0^R K(r,s)g(s)\,ds$ gives second derivative $-g$ and the two stated traces; the affine homogeneous solution is zero since $1+hR=\alpha R>0$. This bounded kernel on a finite square gives an injective compact self-adjoint inverse.
- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md): its eigenvectors span densely because the inverse is self-adjoint and injective. No zero or negative frequency-square occurs: for $v(0)=0$ the form is $\int|v^\prime|^2+h|v(R)|^2$, strictly positive for nonzero $v$, using $|v(R)|^2\le R\int |v^\prime|^2$ if $h<0$. The eigenfunctions are therefore $\sin(kr)$, $k>0$, with $k\cos(kR)+h\sin(kR)=0$. The function $z\cot z$ decreases on each indicated interval since $z-\sin z\cos z>0$ there. Its endpoints are $+\infty,-\infty$ except that its limit at zero is $1$; both required levels are below $1$.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): project $r\sin(\pi r)$ onto each interval eigenfunction. Product-to-sum gives the numerator integral $[J(\pi-k)-J(\pi+k)]/2$ with $J(s)=\int_0^R r\cos(sr)\,dr$, while the squared norm is $R/2-\sin(2kR)/(4k)$. Each coefficient evolves by $e^{-k^2t}$. Completeness gives the initial trace: its squared error in the ball is $4\pi$ times that for $v$ on the interval. The norms of the sine functions are bounded away from zero, hence the $b_n$ are bounded. For times bounded below by a positive number, the exponential dominates every power of $k_n$; use $\sin(kr)/r=k\int_0^1\cos(krs)\,ds$ at the center to differentiate the even radial extension, whose first derivative vanishes there. Thus the series gives a classical heat solution also at the center.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=290), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to Chapter 8, Problem 4(k)–(l), printed pp. 279–280. Representing the solution by a radial Fourier series is posed as an exercise in Problem 4, printed p. 279; parts (k) and (l), printed p. 280, prescribe the two Robin boundary laws and the sine initial data. The substitution given on p. 279 is applied separately at each radius.
