# Local projections and VARs estimate the same impulse responses

**Theorem.** In the [LP and VAR set-up](lp-and-var-impulse-responses.md), for every $h = 0, 1, 2, \dots$,

$$
\theta_h = \sqrt{E(\tilde x_t^2)}\ \beta_h .
$$

The constant of proportionality depends neither on the horizon nor on the response variable, so $\theta_h / \theta_0 = \beta_h / \beta_0$ whenever $\beta_0 \ne 0$.

The source proves this (its Proposition 1, stated with conditional expectations under joint Gaussianity and, as it notes, holding with linear projections without it) as follows:

1. By the Frisch–Waugh theorem for linear projections, $\beta_h = \operatorname{Cov}(y_{t+h}, \tilde x_t) / E(\tilde x_t^2)$ (its equation (4)).
2. $C(L) = A(L)^{-1}$ collects the coefficients of the Wold decomposition

    $$
    w_t = \chi + \sum_{\ell \ge 0} C_\ell u_{t - \ell} = \chi + \sum_{\ell \ge 0} C_\ell B \eta_{t - \ell}
    $$

    with $\chi = C(1) c$, so $\theta_h = \operatorname{Cov}(y_{t+h}, \eta_{x,t})$, where $\eta_{x,t}$ is the $(n_r + 1)$-th entry of $\eta_t$ (its equation (5)).

3. Since $B$ is lower triangular, the $(n_r + 1)$-th row of $B \eta_t = u_t$ gives

    $$
    B_{n_r + 1, n_r + 1}\, \eta_{x,t} = u_{x,t} - E^*(u_{x,t} \mid u_{r,t}),
    $$

    and $E(\eta_{x,t}^2) = 1$, so $\eta_{x,t} = \tilde u_{x,t} / \sqrt{E(\tilde u_{x,t}^2)}$ with $\tilde u_{x,t} = u_{x,t} - E^*(u_{x,t} \mid u_{r,t})$ (its equation (6) and footnote 12).

4. $\tilde u_{x,t} = \tilde x_t$, because

    $$
    u_{x,t} - \tilde x_t = E^*(u_{x,t} \mid r_t, \{w_\tau\}_{\tau < t}) = E^*(u_{x,t} \mid u_{r,t})
    $$

    (its equation (7) and footnote 13).

Combining 2–4 gives

$$
\theta_h = \operatorname{Cov}(y_{t+h}, \tilde x_t) / \sqrt{E(\tilde x_t^2)},
$$

and comparing with 1 gives the theorem.

## Depends on

- [Local projection and recursive VAR impulse responses](lp-and-var-impulse-responses.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../Analysis/hilbert-spaces/orthogonality-and-projections/orthogonal-projections/of-complete-space.md): the projection identities in steps 1, 3 and 4.
- [Frisch–Waugh–Lovell theorem](../../../../Probability/linear-models-multivariate/frisch-waugh-lovell-theorem/frisch-waugh-lovell.md)

## Sources

- M. Plagborg-Møller and C. K. Wolf, "Local projections and VARs estimate the same impulse responses", *Econometrica* 89(2):955–980, 2021, <https://doi.org/10.3982/ECTA17813>: Section 2.1, Proposition 1 and its proof, equations (4)–(7) and footnotes 12–13.
