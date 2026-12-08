# Local average response in a nonseparable model with an endogenous regressor

Consider $y = m(x, \varepsilon)$ with an observed, continuously distributed regressor $x$ and a vector of unobservables $\varepsilon$ that may be dependent on $x$, and let $f(\varepsilon \mid x)$ be the conditional density of $\varepsilon$ given $x$. When $m$ is differentiable in $x$, the *local average response* at $x$ is

$$
\beta(x) = \int m_x(x, \varepsilon)\, f(\varepsilon \mid x)\, d\varepsilon,
$$

the average partial effect of $x$ on $y$ over the unobservables of the units at $x$, holding their distribution fixed; for two values $x', x''$ the finite-change version is

$$
\beta(x'', x') = \int [m(x'', \varepsilon) - m(x', \varepsilon)]\, f(\varepsilon \mid x')\, d\varepsilon.
$$

A *conditioning vector* is an observed $z$ such that, conditional on $z$, the unobservables do not depend on $x$:

$$
f(\varepsilon \mid x, z) = f(\varepsilon \mid z).
$$

In panel or group data, $z$ may be a function of the regressors of all members of the group, as when the distribution of a family effect given the siblings' regressors does not depend on their order (exchangeability).

## Expansion

Statement prerequisites:

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

Proof prerequisites:

None: this page defines objects and states no result that needs a proof.

## Sources

- J. G. Altonji and R. L. Matzkin, "Cross section and panel data estimators for nonseparable models with endogenous regressors", *Econometrica* 73(4):1053–1102, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00609.x>: Section 2.1, equations (2.1) and (2.3), Assumption 2.1 and the finite-change parameter before (2.5); Section 2.2 (exchangeability).
