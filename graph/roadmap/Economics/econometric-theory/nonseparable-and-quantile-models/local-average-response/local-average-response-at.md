# Local average response

For a natural number $n$, any functions
$m, f : \mathbb{R} \times \mathbb{R}^n \to \mathbb{R}$ (curried in Lean) and a real regressor
value $x$, the integral $\int_{\mathbb{R}^n} \partial_x m(x, e)\, f(x, e)\, de$ with respect to
Lebesgue measure on $\mathbb{R}^n$, where $\partial_x m(x, e)$ is the derivative of
$t \mapsto m(t, e)$ at $x$. In the intended reading, $m$ is a structural function of the
regressor and a vector $e$ of unobservables, and $f(x, \cdot)$ is the conditional density of the
unobservables given the regressor value $x$; the definition assumes neither, so $f$ may take
negative values or fail to integrate to $1$. For $n = 0$, $\mathbb{R}^0$ is a single point and
the integral is the value of the integrand there. Lean's conventions apply: the derivative is $0$
where $t \mapsto m(t, e)$ is not differentiable at $x$, and the integral is $0$ when the integrand
is not integrable.

## Sources

- [J. G. Altonji and R. L. Matzkin, *Cross section and panel data estimators for nonseparable models with endogenous regressors* (§2.1, (2.1) and (2.3), p. 1060)](<http://www.econ.ucla.edu/rmatzkin/research/altonjimatzkin.pdf>). What the authors state: in the model $y = m(x, \varepsilon)$, for $m$ differentiable in $x$, the local average response $\beta(x)$ is the integral of the partial derivative $m_x(x, \varepsilon)$ against the conditional density $f(\varepsilon \mid x)$ of the unobservables given $x$. This definition's own conventions, not the source's: the domains ($\mathbb{R}$ for the regressor, $\mathbb{R}^n$ with Lebesgue measure for the unobservables), arbitrary functions $m$ and $f$, the case $n = 0$, and the values where $m$ is not differentiable or the integrand is not integrable.
