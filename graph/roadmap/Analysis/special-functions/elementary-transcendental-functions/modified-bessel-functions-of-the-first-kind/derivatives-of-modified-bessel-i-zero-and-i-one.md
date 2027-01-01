# Derivatives of the modified Bessel functions of orders zero and one

The modified Bessel function of the first kind of order zero, $I_0$, differentiates to the one of order one, $I_1$, and $xI_1(x)$ differentiates back to $xI_0(x)$.

For every real $x$, with $I_0$ and $I_1$ the modified Bessel functions of the first kind of orders $0$ and $1$,

$$I_0'(x) = I_1(x) \qquad\text{and}\qquad \frac{d}{dx}\big(x\,I_1(x)\big) = x\,I_0(x) .$$

## Depends on

- [Modified Bessel function of the first kind of order zero](modified-bessel-i-zero.md)
- [Modified Bessel function of the first kind of order one](modified-bessel-i-one.md)

## Proof depends on

- [Real power series differentiated term by term](../../../calculus-in-normed-spaces/analytic-maps/real-termwise-derivatives/differentiable-at-and-has-sum-real-deriv.md)

## Sources

- F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, Release 1.2.9 of 2026-12-15, §10.29, Eq. 10.29.3 (the first identity) and Eq. 10.29.4 with $k = 1$ and $\nu = 1$, $\big(z^{-1}\,d/dz\big)\big(zI_1(z)\big) = I_0(z)$ (the second, for $x \neq 0$), with the power series 10.25.2, which defines $I_0$ and $I_1$ as entire functions, so that both identities extend to $x = 0$ by continuity; [§10.29](https://dlmf.nist.gov/10.29), [§10.25](https://dlmf.nist.gov/10.25).
