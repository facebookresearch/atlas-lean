# Signed endpoint term in the heat representation

Let $u$ be a classical solution of $u_t=ku_{xx}$ on the positive half-line, in the sub-Gaussian growth class, with initial temperature $g$. For each $x>0$, $u(x,t)\to g(x)$ as $t\downarrow0$. The endpoint traces are continuous for $t>0$, and the derivative trace belongs to $L^1(0,T)$ for every finite $T>0$. For either reflected kernel $G$ and $x,t>0$,

$$u(x,t)=\int_0^\infty G(x,y,t)g(y)\,dy+k\int_0^t\!\big[\partial_yG(x,0,t-\tau)u(0,\tau)-G(x,0,t-\tau)u_x(0,\tau)\big]d\tau.$$

The kernel derivative is in the source coordinate at $y=0$, not in the observation coordinate. Each kernel makes one of the two boundary terms vanish.

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md)
- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integration of a derivative in the Green identity.
- [Product rule in integral form](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/add-integral-mul-add-integral.md): Ivrii integrates once in time and twice in the source coordinate in deriving (3.2.13).
- [Finite-strip Green identity for reflected heat kernels](finite-strip-green-identity-for-reflected-heat-kernels.md): isolates the upper-end boundary term before the spatial cutoff is removed.

## Expansion

The finite-strip Green identity gives the signed boundary terms before taking limits. Pass to the wall and initial slice using the stated traces, justify removal of the upper spatial cutoff under the sub-Gaussian bound in Remark 3.2.1(d), and justify the moving-time Gaussian limit in the derivation of (3.2.13).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=118), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.2, boundary integration leading to (3.2.13), p. 108; (3.2.14)–(3.2.15) and Remark 3.2.1(d), p. 109.
