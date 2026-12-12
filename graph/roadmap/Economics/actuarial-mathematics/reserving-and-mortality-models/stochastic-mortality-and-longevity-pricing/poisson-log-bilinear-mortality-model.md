# Poisson log-bilinear mortality model

For integer ages $x$ and calendar years $t$ in finite index sets, let $\mu_x(t)$ be the force of mortality at age $x$ during year $t$, assumed constant on each age–year square, $\mu_{x+\tau}(t) = \mu_x(t)$ for $0 \le \tau < 1$, so that the one-year survival probability is $p_x(t) = \exp(-\mu_x(t))$. Let $D_{xt}$ be the number of deaths at age $x$ in year $t$ and $E_{xt} > 0$ the corresponding exposure to risk in person-years. The Poisson log-bilinear model specifies

$$D_{xt} \sim \operatorname{Poisson}\bigl(E_{xt}\, \mu_x(t)\bigr), \qquad \mu_x(t) = \exp(\alpha_x + \beta_x \kappa_t),$$

with real parameters subject to $\sum_t \kappa_t = 0$ and $\sum_x \beta_x = 1$. Its log-likelihood is, up to an additive constant,

$$L(\alpha, \beta, \kappa) = \sum_{x, t} \bigl(D_{xt}(\alpha_x + \beta_x \kappa_t) - E_{xt} \exp(\alpha_x + \beta_x \kappa_t)\bigr).$$

*Formalization note.* The declaration also pins the additive constant: it states the identity $\sum_{x,t}\log\operatorname{Poisson}(D_{xt}; E_{xt}\mu_x(t)) = L(\alpha,\beta,\kappa) + \sum_{x,t}(D_{xt}\log E_{xt} - \log(D_{xt}!))$, where the constant depends only on $D$ and $E$.

## Expansion

Statement prerequisites:

None. The statement defines the model in full.

Proof prerequisites:

This page gives a definition; there is no proof.

## Sources

- N. Brouhns, M. Denuit and J. K. Vermunt, "A Poisson log-bilinear regression approach to the construction of projected lifetables", *Insurance: Mathematics and Economics* 31(3):373–393, 2002, <https://doi.org/10.1016/S0167-6687(02)00185-3>, Section 2.1–2.2, (2.1) and the formula for $p_x(t)$; Section 3.1, constraints (3.2); Section 4.1–4.2, model (4.1) and its log-likelihood.
