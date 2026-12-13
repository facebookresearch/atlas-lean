# The instrumental quantile treatment effects model

On a probability space $(\Omega, \mathcal{F}, P)$, let $D \in \{0, 1\}$ be a treatment, $X$ observed covariates, $Z$ an instrument, and $\{Y_d : d \in \{0, 1\}\}$ real potential outcomes; the *quantile treatment response* function $q(d, x, \tau)$ is the $\tau$-quantile of $Y_d$ given $X = x$, the value at $\tau$ of the [quantile function](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md) of that conditional distribution, and $q(1, x, \tau) - q(0, x, \tau)$ is the *quantile treatment effect*. Take the observed outcome $Y$ to be real and the observables and potential outcomes to be measurable. Fix a nonnegative integer $n$. The model is the set of candidates consisting of two measurable real ranks $U_0,U_1$, a measurable selection vector $V$ in $\mathbb R^n$, and a jointly measurable binary selection rule $\delta$. A candidate belongs to the set exactly when A1–A5 below hold for its own ranks, vector and rule. The identities hold almost surely; conditional laws are taken up to null sets of the conditioning variables.

- (A1, potential outcomes) Conditional on $X = x$, for each $d$, $Y_d = q(d, x, U_d)$, where $\tau \mapsto q(d, x, \tau)$ is strictly increasing on $(0,1)$ and is set to zero outside $(0,1)$ and $U_d \sim U(0, 1)$. The variable $U_d$ is the *rank*.
- (A2, independence) Conditional on $X = x$, the ranks $\{U_d\}$ are independent of $Z$.
- (A3, selection) $D = \delta(Z, X, V)$ almost surely.
- (A4, rank invariance or rank similarity) Conditional on $X = x$ and $Z = z$, either (a) the ranks $U_0, U_1$ are equal, or, more generally, (b) the ranks $\{U_d\}$ are identically distributed conditional on $V$.
- (A5, observables) The observed variables are $Y = q(D, X, U_D)$, $D$, $X$ and $Z$, where $U_D = D\, U_1 + (1 - D)\, U_0$.

Rank similarity allows the two ranks to differ for an individual; it requires their conditional distributions given $(X,Z,V)$ to agree.

## Remarks

The source's claims beyond the statement above. Chernozhukov and Hansen (2005), Section 2.3: "Condition A1 restates the basic Skorohod representation (2.5) of potential outcomes with strict monotonicity imposed on the QTR function."

## Expansion

Statement prerequisites:

- [Quantile function of a real measure](../../../../Probability/distributions/distribution-functions/quantile-function-and-inverse-transform-sampling/quantile-function/cdf-quantile.md)

## Sources

- V. Chernozhukov and C. Hansen, "An IV model of quantile treatment effects", *Econometrica* 73(1):245–261, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00570.x>: Section 2.1, equations (2.1)–(2.4); Section 2.2, equation (2.5), conditions A1–A5 and footnote 9, and Section 2.3 (rank similarity, equation (2.9)).
