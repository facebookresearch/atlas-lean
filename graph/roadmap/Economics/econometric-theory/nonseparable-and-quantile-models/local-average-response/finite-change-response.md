# Finite-change local average response

For a natural number $n$, any functions
$m, f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ (curried in Lean) and real regressor values
$x''$ and $x'$, the integral $\int_{\mathbb{R}^n} (m(x'', e) - m(x', e))\, f(x', e)\, de$ with
respect to Lebesgue measure on $\mathbb{R}^n$: the change of $m$ from $x'$ to $x''$, weighted by
$f$ at the initial value $x'$. In the intended reading, $m$ is a structural function of the
regressor and a vector $e$ of unobservables, and $f(x', \cdot)$ is the conditional density of the
unobservables given the regressor value $x'$; the definition assumes neither, so $f$ may take
negative values or fail to integrate to $1$. For $n = 0$, $\mathbb{R}^0$ is a single point and
the integral is the value of the integrand there; for $x'' = x'$ the value is $0$. Lean's
convention applies: the integral is $0$ when the integrand is not integrable.

## Sources

- [J. G. Altonji and R. L. Matzkin, *Cross section and panel data estimators for nonseparable models with endogenous regressors* (§2.1, the finite-change parameter before (2.5), p. 1061)](<http://www.econ.ucla.edu/rmatzkin/research/altonjimatzkin.pdf>). What the authors state: for two values $x'$ and $x''$ of the regressor, the finite-change parameter $\beta(x'', x')$ is the integral of $m(x'', \varepsilon) - m(x', \varepsilon)$ against the conditional density $f(\varepsilon \mid x')$ of the unobservables at the initial value $x'$. This definition's own conventions, not the source's: the domains ($\mathbb{R}$ for the regressor, $\mathbb{R}^n$ with Lebesgue measure for the unobservables), arbitrary functions $m$ and $f$, the case $n = 0$, and the value when the integrand is not integrable.
