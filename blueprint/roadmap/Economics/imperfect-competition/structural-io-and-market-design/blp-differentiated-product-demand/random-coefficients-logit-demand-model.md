# BLP random-coefficients logit differentiated-product demand model

The Berry–Levinsohn–Pakes (BLP) random-coefficients logit model aggregates individual discrete-choice probabilities over heterogeneous consumer tastes into a smooth market-share map from product mean utilities to the open probability simplex.

A **BLP differentiated-product demand model** specifies:

- $J \ge 1$ differentiated inside products $j \in \{1, \dots, J\}$ and an outside option $j = 0$, with observed product characteristics $x_j \in \mathbb{R}^K$, prices $p_j \in \mathbb{R}$, unobserved product-level demand shifters $\xi_j \in \mathbb{R}$, and mean utilities $\delta_j = x_j^\top \beta - \alpha p_j + \xi_j \in \mathbb{R}$;
- a probability distribution $P_\nu$ on $\mathbb{R}^D$ of unobserved consumer taste heterogeneity $\nu_i$ and a measurable taste-interaction term $\mu_{ij} = \mu(x_j, p_j, \nu_i; \theta_2)$ (normalized so $\mu_{i0} = 0$, $\delta_0 = 0$), plus i.i.d. Type-I extreme-value idiosyncratic shocks $\varepsilon_{ij}$;
- individual logit choice probabilities $s_{ij}(\delta, \nu_i)$ and the **aggregate market-share map** $s(\cdot; \theta_2) : \mathbb{R}^J \to \Delta_{++}^J$:

    $$
    s_{ij}(\delta, \nu_i) = \frac{\exp(\delta_j + \mu_{ij})}{1 + \sum_{k=1}^{J} \exp(\delta_k + \mu_{ik})}, \qquad s_j(\delta; \theta_2) = \int_{\mathbb{R}^D} s_{ij}(\delta, \nu_i)\, dP_\nu(\nu_i),
    $$

    for $j = 1, \dots, J$, where $\Delta_{++}^J = \{s \in (0, 1)^J : \sum_{j=1}^{J} s_j < 1\}$ has strictly positive outside-option share $s_0(\delta) = 1 - \sum_{j=1}^{J} s_j(\delta; \theta_2) > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Steven Berry, James Levinsohn, and Ariel Pakes, "Automobile Prices in Market Equilibrium", *Econometrica* 63(4):841–890, 1995, [doi:10.2307/2171802](https://doi.org/10.2307/2171802), Section 2 (Equations (2.1)–(2.5), pp. 844–847).
- Steven T. Berry, "Estimating Discrete-Choice Models of Product Differentiation", *The RAND Journal of Economics* 25(2):242–262, 1994, [doi:10.2307/2555829](https://doi.org/10.2307/2555829), Sections 2–3 (pp. 244–249).
