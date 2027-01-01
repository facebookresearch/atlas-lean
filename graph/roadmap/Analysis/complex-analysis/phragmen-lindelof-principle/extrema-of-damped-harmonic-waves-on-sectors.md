# Exact boundary extrema of exponentially decaying harmonic functions on sectors

On the closed sector $D_m=\{(x,y): |y|\le mx\}$ write $u=e^{-x}\sin y$ and $w=e^{-x}(\cos y-\sin y)$. The following are the global extrema; each displayed point of attainment is unique.

- On $D_1$, $u$ has maximum $e^{-\pi/4}/\sqrt2$ at $(\pi/4,\pi/4)$ and its negative as minimum at $(\pi/4,-\pi/4)$.
- On $D_{\sqrt3}$, $u$ has maximum $\tfrac{\sqrt3}{2} e^{-\pi/(3\sqrt3)}$ at $(\pi/(3\sqrt3),\pi/3)$ and its negative as minimum at $(\pi/(3\sqrt3),-\pi/3)$.
- On $D_{1/\sqrt3}$, $-u$ has maximum $\tfrac12 e^{-\pi/(2\sqrt3)}$ at $(\pi/(2\sqrt3),-\pi/6)$ and its negative as minimum at $(\pi/(2\sqrt3),\pi/6)$.
- On $D_1$, $w$ has maximum $1$ at the vertex and minimum $-e^{-\pi/2}$ at $(\pi/2,\pi/2)$.

Although the sectors are unbounded, neither the maximum nor the minimum is lost at infinity.

## Depends on

- [Is Harmonic On](../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Closed sectors around the positive real axis](closed-sectors-around-the-positive-real-axis.md)

## Proof depends on

- [Maximum principle on a closed sector for harmonic functions decaying at infinity](maximum-principle-on-a-closed-sector-with-decay-at-infinity.md): applied to $u$ and $-u$ on each sector, and to $w$ and $-w$ on $D_1$.
- [Maximum of a damped sine on the half-line](maximum-of-a-damped-sine-on-the-half-line.md): on the boundary rays of $D_m$, where $u(t,\pm mt)=\pm e^{-s/m}\sin s$ with $s=mt$.
- [Harmonicity of the real and imaginary parts of a holomorphic function](../../potential-theory/harmonic-functions-in-the-plane/harmonicity-of-real-and-imaginary-parts.md): $u$ and $w$ are the real parts of $ie^{-z}$ and $(1-i)e^{-z}$.
- [Complex exponential in real coordinates](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-in-real-coordinates.md): for the real parts of $ie^{-z}$ and $(1-i)e^{-z}$.
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Chain rule for derivatives of functions of one variable over normed fields](../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): for $z\mapsto e^{-z}$.
- [Product rule for holomorphic functions](../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md): for the constant multiples $ie^{-z}$ and $(1-i)e^{-z}$.
- [Linear lower bound for the exponential](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/add-one-le-exp.md): $e^{\pi/2}\ge1+\pi/2>\sqrt2$, in the comparisons on the rays of $D_1$.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

- Check the four functions and the sectors against Victor Ivrii, *Partial Differential Equations*, Chapter 7, Problems 10–13, printed pp. 266–267.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=276), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Chapter 7, Problems 10–13, printed pp. 266–267, for the four functions and the sectors they are considered on.

The main result is derived here.
