# Compatibility of Neumann data at the two infinite edges of a strip

Let $f,g\in C_c^\infty(\mathbb R;\mathbb R)$ and consider the harmonic equation on $\mathbb R\times(0,1)$ with $u_y(x,0)=f(x)$ and $u_y(x,1)=g(x)$. Both derivatives use the direction of increasing $y$, not the outward normal. Here a solution is a real continuous function $u$ on $\mathbb R\times[0,1]$ that is $C^2$ on the open strip and satisfies $u_{xx}+u_{yy}=0$ there, and whose partial derivatives of orders one and two extend continuously to $\mathbb R\times[0,1]$ (it is $C^2$ up to each edge locally); the edge conditions are imposed on these extensions. Among such solutions, a bounded solution exists if and only if $\int_{\mathbb R}(f-g)=0$. It is unique up to a constant. A solution tending uniformly in $y$ to zero at **both** horizontal infinities exists if and only if in addition $\int_{\mathbb R}x(f(x)-g(x))\,dx=0$; then it is unique.

When $\int_{\mathbb R}(f-g)=0$, for the bounded solution normalized to tend to zero, uniformly in $y$, at the left end, put $d=f-g$ and $M(x)=\int_{-\infty}^x(x-s)d(s)\,ds$. With $\widehat f(\xi)=\int e^{-i\xi x}f(x)\,dx$ and $\widehat g$ defined in the same way, the Fourier representation is

$$
 u(x,y)=M(x)+\frac1{2\pi}\int_{\mathbb R}e^{ix\xi}\left[\frac{\widehat g(\xi)\cosh(\xi y)-\widehat f(\xi)\cosh(\xi(1-y))}{\xi\sinh\xi}-\frac{\widehat g(\xi)-\widehat f(\xi)}{\xi^2}\right]d\xi .
$$

The bracket is continued at $\xi=0$ before integration. The two terms inside it need not be integrable separately.

## Depends on

- [Is Harmonic On](../uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Test function on an open set](../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)
- [Fourier eq integral](../../harmonic-analysis/fourier-transform/restriction-and-smoothing/fourier-eq-integral.md)
- [Bounded functions](../../partial-differential-equations/singularity-formation-for-the-euler-equations/is-bounded-fun.md)

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)
- [Liouville's theorem for bounded harmonic functions on $\mathbb{R}^n$](liouville-theorem-for-bounded-harmonic-functions.md)

## Expansion

A good expansion links:

- Continuity and differentiation of integrals depending on a parameter under an integrable dominating function.
- For a bounded solution, the mean $m(x)=\int_0^1u(x,y)\,dy$ satisfies $m''=f-g$; hence $\int_{\mathbb R}(f-g)=0$ is necessary.
- For a solution tending to zero at both ends, the first moment $\int_{\mathbb R}x(f(x)-g(x))\,dx$ must also vanish.
- Gluing across a line: a continuous function that is $C^1$ off a line and whose first partial derivatives extend continuously across it is $C^1$.
- Even reflection across both edges of a bounded solution with zero Neumann data gives a bounded harmonic function on the plane (uniqueness up to a constant).
- Decay of the Fourier transform of a test function and of its derivatives.
- The continued bracket of the Fourier representation: smoothness in $(\xi,y)$, its equation in $y$ with the edge data, and the bounds that make the integral converge.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=216), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Problems to §5.3, Problem 2(c), printed pp. 205–206 (Neumann problem on p. 206), for the setting: the Laplace equation in a strip with Neumann data on both edges. The main result is derived here.
