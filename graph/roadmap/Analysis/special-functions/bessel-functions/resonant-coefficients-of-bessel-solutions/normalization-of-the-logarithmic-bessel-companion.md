# Normalization of the logarithmic Bessel companion

Fix an integer $n\ge1$. Use the principal logarithm $-\pi<\arg z<\pi$ near the puncture $z=0$. For the equation

$$z^2u''+zu'+(z^2-n^2)u=0,$$

write the normalized regular solution as $u_1(z)=2^n n!J_n(z)=z^n\sum_{j\ge0}a_jz^j$, with $a_0=1$. A normalized logarithmic companion here means a solution written as

$$u_2(z)=z^{-n}\sum_{j\ge0} b_j z^j+c\operatorname{Log}(z)\,u_1(z),\qquad b_0=1.$$

The two coefficient series are analytic at zero. In recurrence formulas, coefficients with negative index are taken to be zero. Normalizing $b_0$ does not prescribe the coefficient $b_{2n}$.

## Depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../elementary-transcendental-functions/exponential-and-logarithmic-functions/principal-logarithm-holomorphic.md)
- [Bessel function of the first kind](../bessel-j.md)
- [Taylor Series](../../../complex-analysis/several-complex-variables/rings-of-convergent-power-series/taylor-series.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=134), AMS Graduate Studies in Mathematics 140, §4.2, pp. 122–124, (4.59)–(4.60), the normalization (4.66), the logarithmic ansatz (4.67)–(4.68) and the unit leading coefficient in (4.69).
