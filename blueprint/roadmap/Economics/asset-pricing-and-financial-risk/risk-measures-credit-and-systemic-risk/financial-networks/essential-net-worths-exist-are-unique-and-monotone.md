# Essential net worths exist, are unique and are monotone

Consider the setting of [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with cross-holdings satisfying $\sum_j C_{ij} < 1$ for every bank $i$, and assume $\lambda_i > 0$ for every bank $i$.

**Theorem.**

1. For all $p \in \mathbb{R}^n_+$ and $q \ge 0$, the map $\Psi$ has exactly one fixed point, the essential net worths vector $w^*(p, q)$.
2. If $p^1 \ge p^2$ and $q^1 \ge q^2$, then $w^*(p^1, q^1) \ge w^*(p^2, q^2)$.


## Depends on

- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the liquidation fractions $\nu$ and $\mu$ and the map $\Psi$.

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md), [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md) and [iterates of a contracting map converge to its fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md): applied to the self-map $\Psi$ of $\mathbb{R}^n$ with the $\ell^1$ metric $d_1(w, w') = \|w - w'\|_1 = \sum_i |w_i - w'_i|$, which is nonempty and complete, with the constant $\kappa < 1$ for $d_1$ proved on the page (part 1, whose iterates part 2 also uses).

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Lemma 2.2 and its proof in the section “Proofs”, for $\lambda \in [0, 1]^n$. Part 1 there is “directly from Banach's fixed-point theorem applied to $\Psi$”; the contraction estimate used here is proved on this page. Part 2 there is proved for $p$ by the same iteration, with $q$ “analogously”. This page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$.
