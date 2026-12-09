# The instrumental quantile treatment effects model

On a probability space $(\Omega, \mathcal{F}, P)$, let $D \in \{0, 1\}$ be a treatment, $X$ observed covariates, $Z$ an instrument, and $\{Y_d : d \in \{0, 1\}\}$ real potential outcomes; the *quantile treatment response* function $q(d, x, \tau)$ is the $\tau$-quantile of $Y_d$ given $X = x$, the value at $\tau$ of the [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of that conditional distribution, and $q(1, x, \tau) - q(0, x, \tau)$ is the *quantile treatment effect*. The *IVQR model* consists of the following conditions, holding jointly with probability one.

- (A1, potential outcomes) Conditional on $X = x$, for each $d$, $Y_d = q(d, x, U_d)$, where $\tau \mapsto q(d, x, \tau)$ is strictly increasing and $U_d \sim U(0, 1)$. The variable $U_d$ is the *rank*.
- (A2, independence) Conditional on $X = x$, the ranks $\{U_d\}$ are independent of $Z$.
- (A3, selection) $D = \delta(Z, X, V)$ for some unknown function $\delta$ and random vector $V$.
- (A4, rank invariance or rank similarity) Conditional on $X = x$ and $Z = z$, either (a) the ranks $U_0, U_1$ are equal, or, more generally, (b) the ranks $\{U_d\}$ are identically distributed conditional on $V$.
- (A5, observables) The observed variables are $Y = q(D, X, U_D)$, $D$, $X$ and $Z$, where $U_D = D\, U_1 + (1 - D)\, U_0$.

Rank similarity allows the rank to change across treatment states through "slippages" whose distribution, given the information $V$ used in selecting treatment, does not depend on the state.

## Expansion

Statement prerequisites:

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

Proof prerequisites:

None: this page defines objects and states no result that needs a proof. The representation $Y_d = q(d, x, U_d)$ with $U_d$ uniform is the Skorohod (quantile) representation the source cites.

## Sources

- V. Chernozhukov and C. Hansen, "An IV model of quantile treatment effects", *Econometrica* 73(1):245–261, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00570.x>: Section 2.1 with equations (2.1)–(2.5), Section 2.2 with conditions A1–A5 and footnote 9, and Section 2.3 (rank similarity, equation (2.9)).
