# Identification of the local average response through a conditioning vector

In the setting of the [local average response](local-average-response.md), let $x'$ and $x''$ be two values of the regressor, and suppose that $f(x'', z) > 0$ whenever $f(x', z) > 0$ (so that $E(y \mid x'', z)$ is defined on the support of $z$ given $x = x'$), that the conditioning vector satisfies $f(\varepsilon \mid x, z) = f(\varepsilon \mid z)$ for $x \in \{x', x''\}$ and all $z$ with $f(z \mid x') > 0$, and that

$$
\int |m(x'', \varepsilon) - m(x', \varepsilon)|\, f(\varepsilon \mid x')\, d\varepsilon < \infty
$$

and $E|y| < \infty$ given $(x, z)$ for these values. (The common-support condition is implicit in the source, which evaluates $E(y \mid x'', z)$ at every $z$ in the support given $x'$; it is stated here because without it the right side is undefined, for instance when $z = x$.)

**Theorem.**

$$
\beta(x'', x') = \int \bigl[E(y \mid x'', z) - E(y \mid x', z)\bigr]\, f(z \mid x')\, dz .
$$

Holding $z$ fixed holds the distribution of the unobservables fixed, so the difference $E(y \mid x'', z) - E(y \mid x', z)$ is a structural effect, and averaging it over the distribution of $z$ among units at $x'$ recovers the average effect for those units. The source also states a derivative version, $\beta(x) = \int E_x(y \mid x, z) f(z \mid x)\, dz$; differentiating under the integral sign needs a locally integrable envelope for $m_x$ beyond the source's stated conditions, and that version is not stated here.

## Depends on

- [Local average response in a nonseparable model with an endogenous regressor](local-average-response.md)

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md): by the conditioning restriction,

    $$
    E(y \mid x'', z) - E(y \mid x', z) = \int [m(x'', \varepsilon) - m(x', \varepsilon)] f(\varepsilon \mid x', z)\, d\varepsilon;
    $$

    averaging over the law of $z$ given $x = x'$ and using

    $$
    f(\varepsilon \mid x') = \int f(\varepsilon \mid x', z) f(z \mid x')\, dz
    $$

    gives $\beta(x'', x')$.

- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): exchange of the integrals in $\varepsilon$ and $z$, justified by the integrability hypothesis.

## Sources

- J. G. Altonji and R. L. Matzkin, "Cross section and panel data estimators for nonseparable models with endogenous regressors", *Econometrica* 73(4):1053–1102, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00609.x>: Section 2.1, Assumption 2.1, the finite-change parameter and equation (2.5), with the derivative version (2.3)–(2.4).
