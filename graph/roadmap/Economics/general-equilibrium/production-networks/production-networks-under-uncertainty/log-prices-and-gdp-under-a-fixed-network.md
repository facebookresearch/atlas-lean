# Log prices and GDP under a fixed network

Use the [technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md), with the wage as numeraire, and fix techniques $\alpha = (\alpha_1, \dots, \alpha_n)$ with $\alpha_i \in \mathcal A_i$ and a realization of $\varepsilon$. Write $\alpha$ also for the matrix $(\alpha_{ij})$, $a(\alpha) = (\log A_1(\alpha_1), \dots, \log A_n(\alpha_n))$, $L(\alpha) = (I - \alpha)^{-1}$ and $\omega(\alpha)^{\top} = \beta^{\top} L(\alpha)$, which the source calls the vector of Domar weights.

**Theorem.**

1. $I - \alpha$ is invertible, $L(\alpha) = \sum_{k \ge 0} \alpha^k$ has nonnegative entries, and there is exactly one price vector $P \in (0, \infty)^n$ with $P_i = K_i(\alpha_i, P)$ for every $i$, the one with log prices $p = \log P = -L(\alpha)\bigl(\varepsilon + a(\alpha)\bigr)$.
2. At these prices, if $C$ maximizes $Y = \prod_i (C_i/\beta_i)^{\beta_i}$ subject to $\sum_i P_i C_i \le 1$, then log GDP is $y = \log Y = \omega(\alpha)^{\top}\bigl(\varepsilon + a(\alpha)\bigr)$.

The household of the economy maximizes $u(Y)$ with $u$ strictly increasing, so its choice maximizes $Y$.

**Proof.** Row $i$ of $\alpha$ has nonnegative entries with sum at most $\bar\alpha_i < 1$, so by the [Neumann series for the Leontief inverse](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md) $\sum_{k \ge 0} \alpha^k$ converges to $(I - \alpha)^{-1}$, whose entries are therefore nonnegative.

Fix $P \in (0, \infty)^n$. The unit cost $K_i(\alpha_i, P)$ is the least value of $L_i + \sum_j P_j X_{ij}$ over nonnegative inputs with $F(\alpha_i, L_i, X_i) \ge 1$. An input $j$ with $\alpha_{ij} = 0$ does not enter $F(\alpha_i, \cdot)$ and has a positive price, so it is not used at least cost. On the remaining inputs, labor with price $1$ and exponent $1 - \sum_j \alpha_{ij} > 0$ and the goods $j$ with $\alpha_{ij} > 0$, $F(\alpha_i, \cdot)$ is a Cobb–Douglas function with positive exponents summing to one and coefficient $e^{\varepsilon_i} A_i(\alpha_i) \zeta(\alpha_i)$. By [the closed-form Cobb–Douglas cost](../../../producer-theory/cobb-douglas-cost-function/is-least-cobb-douglas-cost.md),

$$K_i(\alpha_i, P) = \frac{1}{e^{\varepsilon_i} A_i(\alpha_i) \zeta(\alpha_i)} \Bigl(\frac{1}{1 - \sum_j \alpha_{ij}}\Bigr)^{1 - \sum_j \alpha_{ij}} \prod_{j : \alpha_{ij} > 0} \Bigl(\frac{P_j}{\alpha_{ij}}\Bigr)^{\alpha_{ij}} = e^{-\varepsilon_i - a_i(\alpha)} \prod_{j=1}^n P_j^{\alpha_{ij}},$$

because

$$\zeta(\alpha_i)^{-1} = (1 - \sum_j \alpha_{ij})^{1 - \sum_j \alpha_{ij}} \prod_j \alpha_{ij}^{\alpha_{ij}},$$

with $0^0 = 1$. Taking logarithms, $P_i = K_i(\alpha_i, P)$ for every $i$ exactly when $p = -(\varepsilon + a(\alpha)) + \alpha p$, that is, $(I - \alpha) p = -(\varepsilon + a(\alpha))$, which has the single solution $p = -L(\alpha)(\varepsilon + a(\alpha))$.

For part 2, write $Y = A \prod_i C_i^{\beta_i}$ with $A = \prod_i \beta_i^{-\beta_i}$; the exponents $\beta_i$ are positive and sum to one. By the same page, the least cost of a bundle with $Y \ge q$ is $(q/A) \prod_i (P_i/\beta_i)^{\beta_i} = q \prod_i P_i^{\beta_i}$. So every bundle with $\sum_i P_i C_i \le 1$ has $Y \le \prod_i P_i^{-\beta_i}$, and a least-cost bundle for $q = \prod_i P_i^{-\beta_i}$ attains this bound. Hence $Y = \prod_i P_i^{-\beta_i}$ at the maximum, and $y = -\beta^{\top} p = \beta^{\top} L(\alpha)(\varepsilon + a(\alpha))$.

## Depends on

- [Technique choice under uncertainty and equilibrium](technique-choice-under-uncertainty-and-equilibrium.md)

## Proof depends on

- [Neumann series for the Leontief inverse when row sums are below one](../../leontief-input-output-model/has-sum-pow-of-row-sum-lt-one.md)
- [The closed-form Cobb–Douglas cost is the least cost](../../../producer-theory/cobb-douglas-cost-function/is-least-cobb-douglas-cost.md)

## Sources

- A. Kopytov, B. Mishra, K. Nimark and M. Taschereau-Dumouchel, "Endogenous production networks under supply chain uncertainty", *Econometrica* 92(5):1621–1659, 2024, <https://doi.org/10.3982/ECTA20629>: Section 2 (the production function (1), household preferences (3)–(6), unit costs (7)–(8) and unit-cost pricing (10)) and Section 3 (the Leontief inverse, Domar weights and Lemma 1, equations (12)–(13)).
