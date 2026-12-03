# Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings

Let $N = \{1, \dots, n\}$ be a set of banks. Bank $i$ holds $r_i \ge 0$ units of a liquid asset of constant price $1$ and $s_i \ge 0$ units of an illiquid asset; it owes bank $j$ the nominal amount $L_{ij} \ge 0$, with $L_{ii} = 0$, and owes $l_i \ge 0$ outside the banking system. Its total liabilities are $\bar p_i = \sum_j L_{ij} + l_i$, and the *relative liabilities matrix* has $\Pi_{ij} = L_{ij} / \bar p_i$ if $\bar p_i > 0$ and $\Pi_{ij} = 0$ otherwise. A *cross-holdings matrix* $C$ has $C_{ij} \ge 0$, the fraction of bank $i$'s equity held by bank $j$, with $C_{ii} = 0$ and $\sum_j C_{ij} < 1$. Bank $i$ can exchange its cross-holdings for cash only at the fraction $\lambda_i \in [0, 1]$ of their value, and $I_i \in \{0, 1\}$ records its order of liquidation: $I_i = 1$ if it exchanges cross-holdings before selling the illiquid asset, $I_i = 0$ otherwise. A defaulting bank realizes only the fraction $\alpha \in [0, 1]$ of its external assets and $\beta \in [0, 1]$ of its interbank assets. The illiquid asset trades at $q = f(\theta)$ when the quantity $\theta$ is sold, for a positive, continuous, decreasing inverse demand function $f : [0, \sum_i s_i] \to (0, \infty)$ with $f(0) = q_0$; let $q_{\min} = f(\sum_i s_i)$.

*Net worths.* For payments $p \in \mathbb{R}^n_+$, price $q \ge 0$ and net worths $w \in \mathbb{R}^n$, the fraction of its cross-holdings that bank $i$ exchanges is

$$
\nu_i(p, q, w) = \min\Big( \frac{\max\big( \bar p_i - r_i - \sum_j \Pi_{ji} p_j - (1 - I_i) s_i q, \ 0 \big)}{\lambda_i \sum_j C_{ji} \max(w_j, 0)}, \ 1 \Big),
$$

and $\mu_i(p, q, w) = \nu_i(p, q, w) \lambda_i + 1 - \nu_i(p, q, w)$. When $\lambda_i > 0$ and the denominator of $\nu_i$ vanishes, its value is immaterial, since $\mu_i$ is used only as a factor of the zero sum $\sum_j C_{ji} \max(w_j, 0)$. When $\lambda_i = 0$ the formula does not define $\nu_i$. An *essential net worths vector* for $(p, q)$ is a fixed point $w^*$ of

$$
\Psi(w) = r + s q + \Pi^\top p + \operatorname{diag}(\mu(p, q, w)) \, C^\top (w \vee 0) - \bar p .
$$

*Equilibrium.* Let $w^*$ assign to each $(p, q) \in \mathbb{R}^n_+ \times (0, \infty)$ an essential net worths vector $w^*(p, q)$. Put $\mu_i(p, q) = \mu_i(p, q, w^*(p, q))$,

$$
\eta_i(p, q) = \sum_j \Pi_{ji} p_j + \mu_i(p, q) \sum_j C_{ji} \max(w^*_j(p, q), 0),
$$

the interbank asset value of bank $i$,

$$
\theta(p, q) = \sum_i \min\Big( \frac{\max\big( \bar p_i - r_i - \sum_j \Pi_{ji} p_j - I_i \lambda_i \sum_j C_{ji} \max(w^*_j(p, q), 0), \ 0 \big)}{q}, \ s_i \Big),
$$

the quantity of the illiquid asset sold, and $\chi_i(p, q) = \bar p_i$ if $r_i + s_i q + \eta_i(p, q) \ge \bar p_i$, $\chi_i(p, q) = \alpha (r_i + s_i q) + \beta \eta_i(p, q)$ otherwise. A *price-payment equilibrium* is a pair $(p^*, q^*) \in [0, \bar p] \times [q_{\min}, q_0]$ with

$$
p^*_i = \chi_i(p^*, q^*) \quad (i \in N), \qquad q^* = f(\theta(p^*, q^*)) :
$$

$p^*$ is a clearing payment vector and $q^*$ a clearing price of the illiquid asset.

*Special cases.* With $s = 0$, $C = 0$ and $\alpha = \beta = 1$, the interbank assets are $\eta_i(p, q) = \sum_j \Pi_{ji} p_j$ and the payment condition reads $p^*_i = \min\big( \bar p_i, r_i + \sum_j \Pi_{ji} p^*_j \big)$, the [Eisenberg–Noe clearing condition](eisenberg-noe-clearing-vectors.md) with outside assets $r_i$ and no shock (if $r_i + \sum_j \Pi_{ji} p^*_j \ge \bar p_i$ the bank pays $\bar p_i$, otherwise it pays its whole asset value). Keeping $\alpha, \beta < 1$ adds bankruptcy costs, $s \ne 0$ fire sales, and $C \ne 0$ cross-holdings.

## Depends on

- [Eisenberg–Noe clearing vectors](eisenberg-noe-clearing-vectors.md): the clearing condition that the payment condition extends.

## Proof depends on

- The reduction to the Eisenberg–Noe condition in the special case is the substitution recorded on the page. Otherwise the page states definitions only.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: section “An integrated financial network model” (external assets, liabilities, cross-holdings, the liquidation fractions $\nu$ and $\mu$, Definition 2.1 of the essential net worths vector, the inverse demand function and $\theta$, bankruptcy costs, Definition 2.3 of a price-payment equilibrium and the special cases).
