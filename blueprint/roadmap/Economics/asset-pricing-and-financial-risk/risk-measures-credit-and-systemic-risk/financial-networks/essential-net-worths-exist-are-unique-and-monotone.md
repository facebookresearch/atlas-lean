# Essential net worths exist, are unique and are monotone

Consider the setting of [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with cross-holdings satisfying $\sum_j C_{ij} < 1$ for every bank $i$, and assume $\lambda_i > 0$ for every bank $i$.

**Theorem.**

1. For all $p \in \mathbb{R}^n_+$ and $q \ge 0$, the map $\Psi$ has exactly one fixed point, the essential net worths vector $w^*(p, q)$.
2. If $p^1 \ge p^2$ and $q^1 \ge q^2$, then $w^*(p^1, q^1) \ge w^*(p^2, q^2)$.

*Proof.* Fix $(p, q)$ and write

$$
d_i = \max\big( \bar p_i - r_i - \sum_j \Pi_{ji} p_j - (1 - I_i) s_i q, \ 0 \big)
$$

and $X_i(w) = \sum_j C_{ji} \max(w_j, 0)$. Since $\lambda_i > 0$, $\nu_i \lambda_i X_i = \min(d_i, \lambda_i X_i)$ (both sides vanish when $X_i = 0$), so

$$
\mu_i(p, q, w) \, X_i(w) = g_i\big( X_i(w) \big), \qquad g_i(x) = x - \frac{1 - \lambda_i}{\lambda_i} \min(d_i, \lambda_i x) .
$$

The function $g_i$ equals $\lambda_i x$ for $\lambda_i x \le d_i$ and $x - (1 - \lambda_i) d_i / \lambda_i$ for $\lambda_i x \ge d_i$. Hence it is continuous, non-decreasing and 1-Lipschitz on $[0, \infty)$, and for fixed $x$ it is non-increasing in $d_i$.

1. $\Psi_i(w)$ $= r_i + s_i q + \sum_j \Pi_{ji} p_j + g_i(X_i(w)) - \bar p_i$. Since $|\max(a, 0) - \max(b, 0)| \le |a - b|$, $|\Psi_i(w) - \Psi_i(w')| \le |X_i(w) - X_i(w')|$ $\le \sum_j C_{ji} |w_j - w'_j|$. Summing over $i$, $\|\Psi(w) - \Psi(w')\|_1 \le \kappa \|w - w'\|_1$ with $\kappa = \max_j \sum_i C_{ji} < 1$. By Banach's fixed-point theorem on the complete metric space $(\mathbb{R}^n, \|\cdot\|_1)$, $\Psi$ has a unique fixed point, and $\Psi^k(w^0) \to w^*(p, q)$ for every $w^0$.
2. Write $\Psi^{(1)}, \Psi^{(2)}$ and $d^{(1)}, d^{(2)}$ for the data $(p^1, q^1)$ and $(p^2, q^2)$, so $d^{(1)}_i \le d^{(2)}_i$. If $w \ge w'$, then $\Psi^{(1)}(w) \ge \Psi^{(2)}(w')$: $r + s q^1 + \Pi^\top p^1 \ge r + s q^2 + \Pi^\top p^2$ because $s, \Pi \ge 0$; $X_i(w) \ge X_i(w')$ because $C \ge 0$; and $g_i$ is non-decreasing in $x$ and non-increasing in $d_i$. Starting both iterations at the same $w^0$, induction gives $(\Psi^{(1)})^k(w^0) \ge (\Psi^{(2)})^k(w^0)$ for every $k$, and letting $k \to \infty$ in part 1 gives $w^*(p^1, q^1) \ge w^*(p^2, q^2)$. $\square$

## Depends on

- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the liquidation fractions $\nu$ and $\mu$ and the map $\Psi$.

## Proof depends on

- [Banach's fixed-point theorem: existence](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md), [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md) and [iterates of a contracting map converge to its fixed point](../../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md): applied to the self-map $\Psi$ of $\mathbb{R}^n$ with the $\ell^1$ metric $d_1(w, w') = \|w - w'\|_1 = \sum_i |w_i - w'_i|$, which is nonempty and complete, with the constant $\kappa < 1$ for $d_1$ proved on the page (part 1, whose iterates part 2 also uses).
- The remaining steps are checked on the page.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Lemma 2.2 and its proof in the section “Proofs”, for $\lambda \in [0, 1]^n$. Part 1 there is “directly from Banach's fixed-point theorem applied to $\Psi$”; the contraction estimate used here is proved on this page. Part 2 there is proved for $p$ by the same iteration, with $q$ “analogously”. This page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$.
