# Laplace transform and integral of a Bessel function of the first kind

The [Laplace transform](../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md) of $J_m(kx)$ has a closed form, and the improper integral $\int_0^\infty J_m(x)\,\mathrm dx$ equals $1$.

Let $m \ge 0$ be an integer and $J_m$ the [Bessel function of the first kind](bessel-j.md) of order $m$. For $k > 0$ and $s > 0$,

$$
\int_0^\infty e^{-sx}\,J_m(kx)\,\mathrm dx = \frac{k^m}{\sqrt{s^2 + k^2}\,\big(s + \sqrt{s^2 + k^2}\big)^m}.
$$

In particular $\int_0^\infty e^{-k|z|}\,J_0(kR)\,\mathrm dk = 1/\sqrt{R^2 + z^2}$ for $R > 0$ and $z \ne 0$. The improper integral $\int_0^\infty J_m(x)\,\mathrm dx$ equals $1$.

## Depends on

- [Bessel function of the first kind](bessel-j.md)
- [The one-sided Laplace transform](../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)

## Proof depends on

None.

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, Princeton University Press, 2026, in its open online edition at <https://galaxiesbook.org>, Appendix B, Section B.3.5 (Bessel functions), Equations (B.51) and (B.52), and Section 7.3.3.1 (the Mestel disk), the remark after Equation (7.42).
- Online edition of Bovy (2026), pages for Appendix B.3 and Section 7.3 read 17 December 2026 (page SHA-256 c370784ba89787a66987379d6298285e85f0c939cf1b97f52f0e30f622606fd6 and 8681643888ed8519a14616fe30345dd13d5eb7459d39704344b5cd2717538651); the locators follow its section and equation numbers.
