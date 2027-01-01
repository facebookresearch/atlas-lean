# Fourier coefficients of the indicator of an arc

Let $\alpha\le\beta\le\alpha+2\pi$, and let $I$ be the arc of the points $e^{iu}$ with $\alpha\le u\le\beta$ on the unit circle, with or without its endpoints. For $\mathbf 1_I(e^{iu})$ as a $2\pi$-periodic function of $u$ and

$$
\widehat{\mathbf 1_I}(k)=\frac1{2\pi}\int_0^{2\pi}\mathbf 1_I(e^{iu})\,e^{-iku}\,du
$$

one has $\widehat{\mathbf 1_I}(0)=(\beta-\alpha)/(2\pi)$ and, for every integer $k\ne0$,

$$
\widehat{\mathbf 1_I}(k)=\frac{e^{-ik\alpha}-e^{-ik\beta}}{2\pi ik}=\frac{\sin(k(\beta-\alpha)/2)}{\pi k}\,e^{-ik(\alpha+\beta)/2}.
$$

In particular $|k\,\widehat{\mathbf 1_I}(k)|\le1/\pi$ for every integer $k$.

## Depends on

- [Fourier coefficient on the additive circle](../fourier-basis-of-the-circle/coefficient.md)

## Proof depends on

- The integral of a $2\pi$-periodic function over an interval of length $2\pi$ does not depend on the starting point of the interval (Mathlib, `Function.Periodic.intervalIntegral_add_eq`), applied to the periodic integrand $u\mapsto\mathbf 1_I(e^{iu})e^{-iku}$, which lets one integrate from $\alpha$ to $\alpha+2\pi$

## Expansion

The proof is one integration of an exponential. No further steps need pages.

## Sources

The formula is elementary, and its proof is given in the description of this change.
