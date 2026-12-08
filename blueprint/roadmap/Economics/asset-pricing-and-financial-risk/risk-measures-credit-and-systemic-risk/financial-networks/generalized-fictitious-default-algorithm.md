# Generalized fictitious default algorithm

Consider the setting of [price-payment equilibria with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md), with $\sum_j C_{ij} < 1$ and $\lambda_i > 0$ for every bank $i$, and with $w^*(p, q)$ the unique essential net worths vector of [essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md).

*The system for a default set.* Let $D \subseteq N$ and $S = N \setminus D$. For $x \in \mathbb{R}^D_+$ and $y \in [q_{\min}, q_0]$, let $p^D(x)$ be the payment vector with entries $x_i$ for $i \in D$ and $\bar p_i$ for $i \in S$, write $w^*(x, y) = w^*(p^D(x), y)$, and for $i \in S$ put

$$
\zeta^D_i(x, y) = \max\Big( \bar p_i - r_i - \sum_{j \in D} \Pi_{ji} x_j - \sum_{j \in S} \Pi_{ji} \bar p_j - I_i \lambda_i \sum_{j \in N} C_{ji} \max(w^*_j(x, y), 0), \ 0 \Big).
$$

The *system for $D$* consists of the equations

$$
x_i = \alpha (r_i + s_i y) + \beta \Big[ \sum_{j \in D} \Pi_{ji} x_j + \sum_{j \in S} \Pi_{ji} \bar p_j + \lambda_i \sum_{j \in N} C_{ji} \max(w^*_j(x, y), 0) \Big] \quad (i \in D),
$$

$$
y = f\Big( \sum_{i \in D} s_i + \sum_{i \in S} \min\Big( \frac{\zeta^D_i(x, y)}{y}, \ s_i \Big) \Big).
$$

For a pair $(\hat x, \hat y)$, a *greatest solution below $(\hat x, \hat y)$* is a solution $(x, y) \le (\hat x, \hat y)$ with $(x, y) \ge (x', y')$ componentwise for every solution $(x', y') \le (\hat x, \hat y)$.

*The algorithm.* It produces pairs $(p^{(k)}, q^{(k)})$, net worths $w^{(k)}$ and default sets $D_k$, with $S_k = N \setminus D_k$.

1. *Start.* Put $k = 0$, $(p^{(0)}, q^{(0)}) = (\bar p, q_0)$, $D_{-1} = \emptyset$, $w^{(0)} = w^*(\bar p, q_0)$ and $D_0 = \{ i : w^{(0)}_i < 0 \}$. If $D_0 = \emptyset$ and $r_i + \sum_j \Pi_{ji} \bar p_j$ $+ I_i \lambda_i \sum_j C_{ji} \max(w^{(0)}_j, 0) \ge \bar p_i$ for every $i$ (no bank defaults and none needs to sell the illiquid asset), stop with $(\bar p, q_0)$. Otherwise go to step 3.
2. *Default set.* Put $D_k = \{ i : w^{(k)}_i < 0 \}$. If $D_k = D_{k-1}$, stop with $(p^{(k)}, q^{(k)})$. Otherwise go to step 3.
3. *Update.* Let $(x, y)$ be the greatest solution of the system for $D_k$ below $(p^{(k)}|_{D_k}, q^{(k)})$. Put $p^{(k+1)} = p^{D_k}(x)$, $q^{(k+1)} = y$ and $w^{(k+1)} = w^*(p^{(k+1)}, q^{(k+1)})$; increase $k$ by one and go to step 2.

Step 3 requires the system for $D_k$ to have a greatest solution below the current pair; when it has none, the algorithm is not defined. The source describes step 3 through “the maximal solution” of the system (Algorithm 3.4, Step 2) and computes it by a recursion started at the current pair (proof of Theorem 3.5); this page uses the greatest solution below the current pair.

## Depends on

- [Price-payment equilibrium with bankruptcy costs, fire sales and cross-holdings](price-payment-equilibrium-with-bankruptcy-costs-fire-sales-and-cross-holdings.md): the model and its quantities.
- [Essential net worths exist, are unique and are monotone](essential-net-worths-exist-are-unique-and-monotone.md): the essential net worths vector $w^*$.

## Proof depends on

- The page states definitions only.

## Sources

- S. Weber and K. Weske, “The joint impact of bankruptcy costs, fire sales and cross-holdings on systemic risk in financial networks”, *Probability, Uncertainty and Quantitative Risk* 2 (2017), article 9, <https://doi.org/10.1186/s41546-017-0020-9>; open-access version of record: <https://link.springer.com/content/pdf/10.1186/s41546-017-0020-9.pdf>: Algorithm 3.4, equations (3)–(6) (for $\lambda \in [0, 1]^n$; this page assumes $\lambda_i > 0$, since the formula for $\nu_i$ does not define it when $\lambda_i = 0$). The source computes $w^{(0)}$ by fixed-point iteration; this page takes $w^*(\bar p, q_0)$ directly. In (4) and (6) this page sums the cross-holdings term $\lambda_i C_{ji} \max(w^*_j(x, y), 0)$ over all $j \in N$, as in $\eta_i$ and $\theta$.
