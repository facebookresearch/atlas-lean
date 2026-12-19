# Separated solution of the root equation

For the root field with $M,\delta>0$ and $m>1$, put

$$a_m=\frac{m\,2^{1/m}}{m-1}\frac{\delta}{M},\qquad p_m=\frac{m}{m-1}.$$

The holomorphic solution germ with $w(0)=0$ is

$$w_m(z)=\delta\left[\left(1+\frac{z}{a_m}\right)^{p_m}-1\right].$$

The power is taken with the logarithm that is zero at $1$. The formula describes a germ: the original equation is asserted near $z=0$, where the values stay in the state disc.

## Depends on

- [A root field on the state disc](a-root-field-on-the-state-disc.md)
- [Holomorphic Germs](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs.md)

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md)
- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md)
- [Fundamental theorem of contour integration](../cauchy-theory/contour-integrals-and-antiderivatives/contour-integral-of-has-deriv-at.md): apply to a primitive of the separated power in a neighborhood of $w=0$.

## Expansion

Attach the separation step in the example on p. 113: integrate the power of $1+w/\delta$ on the branch at $w=0$ and use $w(0)=0$ to fix the integration constant.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=124), AMS Graduate Studies in Mathematics 140, §4.1, printed p. 113, the explicit separated solution and the value of $a_m$ in the second display of the example after (4.9).
