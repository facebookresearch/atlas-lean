# Partially linear model and the post-double-selection estimator

For $i = 1, \dots, n$ let $\omega_i = (y_i, d_i, z_i)$ be independent, not necessarily identically distributed, observations of an outcome $y_i \in \mathbb{R}$, a scalar treatment $d_i \in \mathbb{R}$ and confounding factors $z_i$, following the *partially linear model*

$$
y_i = d_i \alpha_0 + g(z_i) + \zeta_i, \quad E[\zeta_i \mid z_i, d_i] = 0, \qquad d_i = m(z_i) + v_i, \quad E[v_i \mid z_i] = 0,
$$

with unknown functions $g, m$ and target parameter $\alpha_0 \in \mathbb{R}$. A dictionary of controls $x_i = P(z_i) \in \mathbb{R}^p$, whose dimension $p = p_n$ may exceed $n$, is used to approximate $g$ and $m$: $g(z_i) = x_i'\beta_{g0} + r_{gi}$ and $m(z_i) = x_i'\beta_{m0} + r_{mi}$. Substituting the second equation into the first gives the reduced form $y_i = x_i'\bar\beta_0 + \bar r_i + \bar\zeta_i$ with $\bar\beta_0 = \alpha_0\beta_{m0} + \beta_{g0}$, $\bar r_i = \alpha_0 r_{mi} + r_{gi}$ and $\bar\zeta_i = \alpha_0 v_i + \zeta_i$.

Write $E_n[f] = n^{-1}\sum_{i=1}^n f(\omega_i)$. Given

- a set $\hat I_1 \subseteq \{1, \dots, p\}$ of controls selected by a variable selector applied to the data $(d_i, x_i)_{i \le n}$ (the treatment equation),
- a set $\hat I_2$ selected by a variable selector applied to $(y_i, x_i)_{i \le n}$ (the reduced-form outcome equation), and
- an optional *amelioration set* $\hat I_3$ of further controls chosen by the analyst,

let $\hat I = \hat I_1 \cup \hat I_2 \cup \hat I_3$. The *post-double-selection estimator* $(\check\alpha, \check\beta)$ is the least squares fit of $y_i$ on $d_i$ and the selected controls:

$$
(\check\alpha, \check\beta) \in \operatorname*{arg\,min}_{\alpha \in \mathbb{R},\ \beta \in \mathbb{R}^p} \bigl\{ E_n[(y_i - d_i\alpha - x_i'\beta)^2] : \beta_j = 0 \text{ for all } j \notin \hat I \bigr\}.
$$

When both selectors are the source's feasible Lasso, a weighted $\ell_1$-penalized least squares with data-driven penalty loadings on the coefficients (the unweighted [Lagrangian Lasso objective](../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-objective.md) is background, not its definition), $\check\alpha$ is the *post-double-Lasso* estimator.

Selecting controls from both equations, rather than from the outcome equation alone, is what makes the estimator robust to moderate selection mistakes: a control strongly related to the treatment but only weakly to the outcome is still included.

## Depends on

None: the definition uses only conditional expectations, least squares and index sets; the variable selectors are inputs.

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- A. Belloni, V. Chernozhukov and C. Hansen, "Inference on treatment effects after selection among high-dimensional controls", *Review of Economic Studies* 81(2):608–650, 2014, <https://doi.org/10.1093/restud/rdt044>: Section 2.1 with equations (2.2)–(2.5), Section 2.2 with equations (2.6)–(2.9).
