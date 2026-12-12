# Compatibility of Neumann data at the two infinite edges of a strip

Let $f,g\in C_c^\infty(\mathbb R;\mathbb R)$ and consider the harmonic equation on $\mathbb R\times(0,1)$ with $u_y(x,0)=f(x)$ and $u_y(x,1)=g(x)$. Both derivatives use the direction of increasing $y$, not the outward normal. Among solutions that are $C^2$ up to each edge locally, a bounded solution exists if and only if $\int_{\mathbb R}(f-g)=0$. It is unique up to a constant. A solution tending uniformly in $y$ to zero at **both** horizontal infinities exists if and only if in addition $\int_{\mathbb R}x(f(x)-g(x))\,dx=0$; then it is unique.

For the bounded solution normalized to tend to zero at the left end, put $d=f-g$ and $M(x)=\int_{-\infty}^x(x-s)d(s)\,ds$. With $\widehat f(\xi)=\int e^{-i\xi x}f(x)\,dx$, the Fourier representation is

$$
 u(x,y)=M(x)+\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}\left[\frac{\widehat g(\xi)\cosh(\xi y)-\widehat f(\xi)\cosh(\xi(1-y))}{\xi\sinh\xi}-\frac{\widehat g(\xi)-\widehat f(\xi)}{\xi^2}\right]d\xi .
$$

The bracket is continued at $\xi=0$ before integration. The two terms inside it need not be integrable separately.

## Depends on

- [Is Harmonic On](../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): in the strip interior harmonicity means $u_{xx}+u_{yy}=0$.
- [Test function on an open set](../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): the two prescribed edge derivatives are smooth compactly supported functions of the horizontal variable.
- [Fourier eq integral](../../harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-eq-integral.md): the transform is taken in $x$ only, with angular frequency and no forward prefactor.

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): for any bounded solution let $m(x)=\int_0^1u(x,y)\,dy$. Differentiating twice on compact intervals gives $m^{\prime\prime}=f-g=d$. Outside the support of $d$, this bounded function is affine, hence constant on each tail. Its two zero tail slopes force $\int d=0$. In that case $m=M+\mathrm{constant}$ and $M$ has tail values $0$ and $-\int s d(s)\,ds$. Return to zero on both tails therefore requires the first moment condition.
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md): at $\xi\ne0$ the first multiplier in the brackets solves $U_{yy}=\xi^2 U$ with $U_y(0)=\widehat f$ and $U_y(1)=\widehat g$. Call the bracket $W$. After subtraction, $W_{yy}-\xi^2W=\widehat g-\widehat f$ and the same boundary slopes hold. Near zero, the Taylor expansions of $\cosh(\xi y)$ and $\xi/\sinh\xi$ show that the pole cancels smoothly and uniformly for $0\le y\le1$. For $|\xi|\ge1$, the hyperbolic quotients and their derivatives through two in $y$ or one in $\xi$ grow at most polynomially, uniformly on the closed strip in $y$. The data transforms and their derivatives decay rapidly. Thus inversion and differentiation are legitimate, giving $\Delta(\mathcal F^{-1} W)=g-f$ and the prescribed slopes. Integration by parts once in $\xi$ bounds $|\mathcal F^{-1}W|$ by a constant times $1/|x|$, uniformly in $y$, because the $L^1$ norms of $\partial_\xi W$ are uniformly bounded. Adding $M$, whose second derivative is $f-g$, proves sufficiency and the claimed limits.
- [Liouville's theorem for bounded harmonic functions on $\mathbb{R}^n$](liouville-theorem-for-bounded-harmonic-functions.md): the difference of two bounded solutions has zero normal derivative on both edges. Repeated even reflection gives a bounded harmonic function on the plane. The extension is $C^2$ across each edge: the odd first normal and mixed derivatives vanish there, the latter by tangential differentiation of the zero trace. Liouville’s theorem makes the extension constant. Prescribing its left limit fixes that constant.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=216), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §5.3, Problem 2(c), printed pp. 205–206 (Neumann problem on p. 206); strip Fourier equation in §5.3.5, (5.3.26)–(5.3.31), p. 202. The Fourier solution and compatibility question are posed as an exercise in Problem 2(c). The exercise does not prescribe behavior at horizontal infinity; this solution distinguishes boundedness from decay at both ends for smooth compactly supported data.
