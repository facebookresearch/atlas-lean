# Weighted sums of extremely heavy-tailed losses dominate a single loss

For a distribution function $F$ of a nonnegative random variable with essential infimum $0$ (so $F(x) > 0$ for every $x > 0$), let $h_F(x) = -\log F(1/x)$ for $x \in (0, \infty)$. Say $F \in \mathcal H$ if $h_F$ is subadditive, $h_F(x + y) \le h_F(x) + h_F(y)$ for all $x, y > 0$, and $F \in \mathcal H_s$ if the inequality is strict for all $x, y > 0$. Random variables $X_1, \dots, X_n$ are negatively lower orthant dependent if $\mathbb P(X_1 \le x_1, \dots, X_n \le x_n)$ $\le \prod_{i} \mathbb P(X_i \le x_i)$ for all $x_1, \dots, x_n \in \mathbb R$.

Let $X$ have distribution function $F \in \mathcal H$, and let $X_1, \dots, X_n$ be negatively lower orthant dependent, each with the law of $X$. Then for all weights $\theta_1, \dots, \theta_n \in (0, 1)$ with $\sum_i \theta_i = 1$, the weighted sum is stochastically larger than $X$:

$$\mathbb P(X \le x) \ge \mathbb P(\theta_1 X_1 + \dots + \theta_n X_n \le x) \quad \text{for all } x \in \mathbb R,$$

and if $F \in \mathcal H_s$ the inequality is strict for every $x > 0$. Independent losses are a special case.

## Depends on

- [First-order stochastic domination](../../../../Probability/correlation-inequalities/first-order-stochastic-domination/first-order-stochastic-domination.md): the order in which the weighted sum dominates $X$.

## Proof depends on

- [Characterizations and closure properties of stochastic domination](../../../../Probability/correlation-inequalities/first-order-stochastic-domination/stochastic-domination-characterizations.md): on $\mathbb R$, domination is the pointwise order of distribution functions, so the inequality below gives it. For $x < 0$ both sides are $0$, since the variables are nonnegative. For $x \ge 0$, $\{\sum_i \theta_i X_i \le x\}$ $\subseteq \{\theta_1 X_1 \le x, \dots, \theta_n X_n \le x\}$ because every summand is nonnegative, and negative lower orthant dependence bounds the probability of the right side by $\prod_i F(x/\theta_i)$. At $x = 0$ this product is at most $F(0)$. For $x > 0$ it equals $\exp\bigl(-\sum_i h_F(\theta_i/x)\bigr)$, and subadditivity of $h_F$ applied $n - 1$ times gives $\sum_i h_F(\theta_i/x) \ge h_F\bigl(\sum_i \theta_i/x\bigr)$ $= h_F(1/x) = -\log F(x)$, so the product is at most $F(x)$, with strict inequality when $F \in \mathcal H_s$ (the weights lie in $(0, 1)$, so $n \ge 2$).

## Sources

- Y. Chen and S. Shneer, "Risk aggregation and stochastic dominance for a class of heavy-tailed distributions", *ASTIN Bulletin* 56(1):206–219, 2026, <https://doi.org/10.1017/asb.2025.10053>, Definitions 1–3 and Theorem 1 with its proof.
