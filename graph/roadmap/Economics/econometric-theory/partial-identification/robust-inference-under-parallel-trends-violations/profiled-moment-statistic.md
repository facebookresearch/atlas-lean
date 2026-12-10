# Profiled studentized statistic for linear moment inequalities

Let $\tilde\Sigma$ be a symmetric positive semidefinite $k \times k$ matrix whose diagonal entries are positive, let

$$
\tilde\sigma = (\tilde\Sigma_{11}^{1/2}, \dots, \tilde\Sigma_{kk}^{1/2}),
$$

and let $\tilde X$ be a $k \times (\bar T - 1)$ matrix. For $y \in \mathbb{R}^k$ the *profiled studentized statistic* is

$$
\hat\eta(y) = \inf\bigl\{\eta \in \mathbb{R} : \text{there is } \tilde\tau \in \mathbb{R}^{\bar T - 1} \text{ with } y - \tilde X\tilde\tau \le \tilde\sigma\,\eta\bigr\}, \qquad (14)
$$

with the inequality entrywise. The set is nonempty (take $\tilde\tau = 0$ and $\eta = \max_j y_j/\tilde\sigma_j$), so $\hat\eta(y) \in [-\infty, \infty)$; it is the smallest value of the largest studentized moment $\max_j (y - \tilde X\tilde\tau)_j/\tilde\sigma_j$ over the nuisance parameter. When $\bar T = 1$ there is no nuisance parameter and $\hat\eta(y) = \max_j y_j/\tilde\sigma_j$.

In the [moment-inequality representation](moment-inequality-representation.md) the statistic is applied to $y = A\hat\beta_n - d - \tilde A_{(\cdot,1)}\bar\theta$ with $\tilde\Sigma = A\Sigma_n A^{\top}$, where $\Sigma_n$ is the variance of the event-study estimator $\hat\beta_n$; the positive diagonal holds when $\Sigma_n$ is positive definite and $A$ has no zero row.

## Depends on

- [Testing a value of the target as linear moment inequalities with linear nuisance parameters](moment-inequality-representation.md)

## Proof depends on

None: this page defines objects and states no result that needs a proof.

## Sources

- A. Rambachan and J. Roth, "A more credible approach to parallel trends", *Review of Economic Studies* 90(5):2555–2591, 2023, <https://doi.org/10.1093/restud/rdad018>: Section 3.2.1, equation (14) and footnote 16 (the value $-\infty$). The source writes a minimum; the page writes the infimum, which the source's footnote 16 implicitly allows to be $-\infty$. The equality of (14) with the dual program (15) is not stated here (see the card's held components).
