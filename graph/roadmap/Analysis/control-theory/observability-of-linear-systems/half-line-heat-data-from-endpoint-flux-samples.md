# Half-line heat data from endpoint flux samples

Let $k,T>0$ and $g\in L^1(0,\infty;\mathbb R)$. Let $u$ be the reflected Gaussian solution of $u_t=ku_{xx}$ on the positive half-line with initial temperature $g$ and $u(0,t)=0$. Write $J_g(t)=k\,u_x(0+,t)$ for the outward heat flux: the sign accounts for the outward normal at the left endpoint. The countable set of exact samples

$$
 J_g\!\left(\frac{T}{n+1}\right),\qquad n=0,1,2,\ldots,
$$

determines $g$ up to equality almost everywhere. No finite first moment of $g$ is required.

This does not give stable inversion in the supremum norm of the samples. In fact there are nonnegative functions $g_R$ of unit $L^1$ norm for which $\sup_{0<t\le T}|J_{g_R}(t)|\to0$ as $R\to\infty$, even if the entire flux trace up to $T$ is observed.

## Depends on

- [Gaussian solution of the diffusion equation on the line](../../partial-differential-equations/heat-equation/fick-diffusion/gauss.md): put $G_t(z)=(4\pi kt)^{-1/2}e^{-z^2/(4kt)}$. The solution meant here is $u(x,t)=\int_0^\infty[G_t(x-y)-G_t(x+y)]g(y)\,dy$; no uniqueness among unrestricted heat solutions is needed.

## Proof depends on

- [Gauss xderiv value](../../partial-differential-equations/heat-equation/fick-diffusion/gauss-xderiv-value.md): at $x=0$ the difference of the two spatial derivatives is $yG_t(y)/(kt)$. Consequently $t\sqrt{4\pi kt}\,J_g(t)=\int_0^\infty y e^{-y^2/(4kt)}g(y)\,dy$.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): for each fixed positive $t$, $G_t^\prime$ is bounded on the line, so twice its supremum times $|g(y)|$ dominates the differentiated integrand, also near $x=0$. For the instability take $g_R=\mathbf1_{[R,R+1]}$. For $R^2\ge6kT$ and $y\ge R$, $t^{-3/2}e^{-y^2/(4kt)}$ is nondecreasing on $(0,T]$, as seen by differentiating its logarithm. The flux formula then bounds the entire trace there by $(R+1)e^{-R^2/(4kT)}/(T\sqrt{4\pi kT})$, which tends to zero although $\|g_R\|_1=1$.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): put $s=1/(4kT)$ and $t_n=T/(n+1)$. Push the signed measure $y e^{-s y^2}g(y)\,dy$ forward under $y\mapsto z=sy^2$, and call the result $\nu$. This measure is finite because its weight is bounded. Its transform at integer $n\ge0$ is $\int e^{-nz}\,d\nu(z)=t_n\sqrt{4\pi kt_n}\,J_g(t_n)$. If two profiles give the same samples, the signed difference measure has all these transforms zero. Its positive and negative parts therefore have identical transforms at every nonnegative integer, so the linked uniqueness theorem gives equality of the two parts. The map $y\mapsto sy^2$ is a Borel bijection of $(0,\infty)$ onto itself with measurable inverse. Pulling back the zero difference and using $ye^{-s y^2}>0$ there shows that the original profiles agree almost everywhere.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=117), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.3)–(3.2.4), printed pp. 106–107, for the Gaussian and its reflected Dirichlet kernel. Deriving the half-line Dirichlet solution formula by continuation is posed as an exercise in Problem 2(a), printed p. 121. The reciprocal-time observation rule and the instability for initial data supported far from the endpoint are deductions here, not claims of the exercise.
