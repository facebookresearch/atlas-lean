# Laplace transform and integral of a Bessel function of the first kind

The [Laplace transform](../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md) of $J_m(kx)$ has a closed form, and at the edge of its range it gives $\int_0^\infty J_m(x)\,\mathrm dx = 1$.

Let $m \ge 0$ be an integer and $J_m$ the [Bessel function of the first kind](bessel-j.md) of order $m$. For $k > 0$ and $s > 0$,

$$
\int_0^\infty e^{-sx}\,J_m(kx)\,\mathrm dx = \frac{k^m}{\sqrt{s^2 + k^2}\,\big(s + \sqrt{s^2 + k^2}\big)^m}.
$$

In particular $\int_0^\infty e^{-k|z|}\,J_0(kR)\,\mathrm dk = 1/\sqrt{R^2 + z^2}$ for $R > 0$ and $z \ne 0$, and the improper integral $\int_0^\infty J_m(x)\,\mathrm dx$ equals $1$.

## Depends on

- [Bessel function of the first kind](bessel-j.md)
- [The one-sided Laplace transform](../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md)

## Proof depends on

- The Abelian theorem for the Laplace transform: if $\int_0^\infty f(x)\,\mathrm dx$ converges as an improper integral, then $\int_0^\infty e^{-sx}f(x)\,\mathrm dx$ tends to it as $s \to 0^+$ (not yet a graph page)

## Expansion

- Prove the formula for the Laplace transform of $J_m(kx)$ (stated without proof in Bovy, 2026, Appendix B, §B.3.5, Equation (B.51)).
- Prove that taking $m = 0$, transform variable $k$ and $s = |z|$ gives $\int_0^\infty e^{-k|z|}J_0(kR)\,\mathrm dk = 1/\sqrt{R^2 + z^2}$ (stated without proof in Bovy, 2026, §7.3.3.1, after Equation (7.42), citing its Equation (B.51)).
- Prove that, letting $s \to 0^+$ with $k = 1$, the improper integral $\int_0^\infty J_m(x)\,\mathrm dx$, which converges, equals the limit $1$ (stated without proof in Bovy, 2026, Appendix B, §B.3.5, Equation (B.52)).

## Sources

- J. Bovy, *Dynamics and Astrophysics of Galaxies*, Princeton University Press, 2026, in its open online edition at <https://galaxiesbook.org>, Appendix B, Section B.3.5 (Bessel functions), and Section 7.3.3.1 (the Mestel disk).
- Online edition of Bovy (2026), pages for Appendix B.3 and Section 7.3 read 17 December 2026 (page SHA-256 c370784ba89787a66987379d6298285e85f0c939cf1b97f52f0e30f622606fd6 and 8681643888ed8519a14616fe30345dd13d5eb7459d39704344b5cd2717538651); the step locators follow its section and equation numbers.
