# Spacing of trigonometric zeros under backward heat flow

Let $N\ge1$, $\kappa>0$, and let $f$ be a real trigonometric polynomial of degree exactly $N$ with $2N$ distinct zeros on the circle of length $2\pi$. Write $f=\sum_{k=0}^N H_k$, where $H_0$ is constant and $H_k(x)=a_k\cos(kx)+b_k\sin(kx)$ for $k>0$. The solution at elapsed **backward time** $s\ge0$ from this datum is

$$
 F(s,x)=\sum_{k=0}^N e^{\kappa k^2s}H_k(x),\qquad F_s=-\kappa F_{xx}.
$$

Its backward existence interval is all of $[0,\infty)$: the finite sum solves the equation at every finite $s$, and each harmonic coefficient is fixed by its scalar evolution equation. This asserts no well-posedness for general smooth data. All $2N$ zeros remain real and simple throughout this interval. In increasing real lifts $x_1(s)<\cdots<x_{2N}(s)<x_1(s)+2\pi$, they satisfy

$$
 x_i'=\kappa\sum_{j\ne i}\cot\!\left(\frac{x_i-x_j}{2}\right).
$$

Set $x_{2N+1}=x_1+2\pi$. Let $d_-(s)$ and $d_+(s)$ be the minimum and maximum of the gaps $x_{i+1}-x_i$, and put $g=\pi/N$. For every $s\ge s_0\ge0$,

$$
 0\le g-d_-(s)\le e^{-\kappa N(s-s_0)}(g-d_-(s_0)),\qquad
 0\le d_+(s)-g\le e^{-\kappa N(s-s_0)}(d_+(s_0)-g).
$$

The limiting regular polygon consists of the zeros $\xi_i$ of the **initial top harmonic** $H_N$, with corresponding cyclic labeling and lifts. If $H_N$ is the only nonzero harmonic, the zeros are stationary. Otherwise let $h<N$ be the largest index with $H_h\not\equiv0$ (allow $h=0$), and set $\omega=\kappa(N^2-h^2)$. Then

$$
 \lim_{s\to\infty}e^{\omega s}\big(x_i(s)-\xi_i\big)=-\frac{H_h(\xi_i)}{H_N'(\xi_i)},\qquad
 \lim_{s\to\infty} e^{\omega s}\max_i |x_i(s)-\xi_i|=\max_i\left|\frac{H_h(\xi_i)}{H_N'(\xi_i)}\right|>0.
$$

The first coefficient can vanish for individual zeros. The second formula gives the exact displacement rate for the configuration, not an assertion that every gap decays at that rate.

## Depends on

- [Trigonometric polynomials](trig-poly.md)
- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../fourier-coefficients/convolutions-and-translates-on-the-circle/t.md)

## Proof depends on

- [Implicit function theorem](../../../real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=220), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.6), printed p. 210, for the forward exponential decay of a separated heat mode on the interval, and §6.1.3(c), printed p. 212, for the periodic endpoint conditions. The main result is derived here.
