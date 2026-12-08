# Local projection and recursive VAR impulse responses

Let `$w_t = (r_t', x_t, y_t, q_t')'$`, `$t \in \mathbb{Z}$`, be a vector time series of square-integrable real random variables, where `$r_t$` and `$q_t$` are `$n_r \times 1$` and `$n_q \times 1$` vectors of controls (possibly empty) and `$x_t, y_t$` are scalar. For a set `$S$` of square-integrable random variables, write `$E^*(v \mid S)$` for the orthogonal projection of `$v$` in `$L^2$` onto the closed linear span of `$S$` and the constant `$1$` (the _linear projection_), applied entrywise to vectors. The setting assumes:

1. `$\{w_t\}$` is covariance stationary and purely nondeterministic, with an everywhere nonsingular spectral density matrix and absolutely summable Wold decomposition coefficients (the source's Assumption 1).
2. The _VAR(__`$\infty$`__) projection_ has the form

$$
E^*(w_t \mid \{w_\tau\}_{\tau < t}) = c + \sum_{\ell = 1}^{\infty} A_\ell w_{t - \ell},
$$

with matrices `$A_\ell$`, the series converging in `$L^2$`, and the lag polynomial `$A(L) = I - \sum_{\ell \ge 1} A_\ell L^\ell$` has an inverse `$C(L) = \sum_{\ell \ge 0} C_\ell L^\ell = A(L)^{-1}$` with absolutely summable matrix coefficients.

3. The innovation `$u_t = w_t - E^*(w_t \mid \{w_\tau\}_{\tau < t})$` has a positive definite covariance matrix `$\Sigma_u = E(u_t u_t')$`, and the _LP innovation_ `$\tilde x_t = x_t - E^*(x_t \mid r_t, \{w_\tau\}_{\tau < t})$` has `$E(\tilde x_t^2) > 0$`.

**Local projection.** For each horizon `$h = 0, 1, 2, \dots$`, let `$H'_t$` be the closed linear span of `$1$`, the entries of `$r_t$` and the entries of all `$w_\tau$` with `$\tau < t$`. The linear projection of `$y_{t+h}$` onto the span of `$x_t$` and `$H'_t$` can be written uniquely as `$\beta_h x_t + v_h$` with `$v_h \in H'_t$`. The _LP impulse response function_ of `$y_t$` with respect to `$x_t$` is `$\{\beta_h\}_{h \ge 0}$`. The source writes this projection as

$$
y_{t+h} = \mu_h + \beta_h x_t + \gamma_h' r_t + \sum_{\ell \ge 1} \delta_{h,\ell}' w_{t-\ell} + \xi_{h,t}
$$

with projection residual `$\xi_{h,t}$` (its equation (1)).

**Recursive VAR.** Let `$\Sigma_u = B B'$` be the Cholesky factorization, with `$B$` lower triangular with positive diagonal, and `$\eta_t = B^{-1} u_t$`. Since `$x_t$` and `$y_t$` are the `$(n_r + 1)$`-th and `$(n_r + 2)$`-th entries of `$w_t$`, the _VAR impulse response function_ of `$y_t$` with respect to an innovation in `$x_t$` is `$\{\theta_h\}_{h \ge 0}$` with

$$
\theta_h = C_{n_r + 2, \bullet, h}\, B_{\bullet, n_r + 1},
$$

the `$(n_r + 2)$`-th row of `$C_h$` times the `$(n_r + 1)$`-th column of `$B$`. The controls `$r_t$` are ordered before `$x_t$` and `$q_t$` after `$y_t$`.

_Uniqueness of_ _`$\beta_h$`__._ `$H'_t$` is a closed subspace of the complete space `$L^2$`, so it has an orthogonal projection, and `$x_t = \tilde x_t + E^*(x_t \mid r_t, \{w_\tau\}_{\tau < t})$` with `$\tilde x_t \perp H'_t$` and `$\tilde x_t \ne 0$`. Hence

$$
\operatorname{span}(x_t) + H'_t = \operatorname{span}(\tilde x_t) \oplus H'_t
$$

is closed, the projection of `$y_{t+h}$` onto it lies in it, and if `$\beta x_t + v = \beta' x_t + v'$` with `$v, v' \in H'_t$`, then `$(\beta - \beta') \tilde x_t \in H'_t$`, so `$\beta = \beta'$`.

The source assumes, in addition, that `$\{w_t\}$` is jointly Gaussian (its Assumption 2), only so as to write conditional expectations in place of linear projections; this page writes linear projections and does not assume Gaussianity. The source states items 2 and 3 as consequences of its Assumption 1 (its footnote 9 obtains the VAR(`$\infty$`) representation by inverting the Wold representation); this page assumes them.

## Expansion

Statement prerequisites:

- [$L^p$ is complete for $1 \le p \le \infty$](../../../../MeasureTheory/lp-spaces/completeness-of-lp-spaces/inst-complete-space.md)
- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md)

Proof prerequisites:

- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/of-complete-space.md): the projections $E^*$ and the uniqueness of $\beta_h$.

## Sources

- M. Plagborg-Møller and C. K. Wolf, "Local projections and VARs estimate the same impulse responses", *Econometrica* 89(2):955–980, 2021, <https://doi.org/10.3982/ECTA17813>: Section 2.1, Assumptions 1–2, equations (1) and (3), Definitions 1–2 and footnotes 9 and 11.
