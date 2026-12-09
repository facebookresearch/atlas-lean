# Without learning, the low type's experimentation is excluded or undistorted

Modify the model of [contracting for experimentation with hidden ability and hidden effort](first-best-when-effort-or-ability-is-observable.md) so that the project is known to be good, $\beta_0 = 1$, and the interaction ends after an exogenous final period $\bar T \ge 1$, so that contracts have termination dates $T \le \bar T$; keep $\lambda_L > c$. Both types' first-best stopping times are then $\bar T$. For $T \in \{0, 1, \dots, \bar T\}$ let

$$
\hat V(T) = (1 - \mu_0) \sum_{t=1}^T \delta^t (1 - \lambda_L)^{t-1} (\lambda_L - c) - \mu_0 \sum_{t=1}^T \delta^t \Big[ l_t(T) \big((1 - \lambda_H)^t - (1 - \lambda_L)^t\big) - c \big((1 - \lambda_H)^{t-1} - (1 - \lambda_L)^{t-1}\big) \Big],
$$

where $l_t(T) = -(1 - \delta)\, c / \lambda_L$ for $t < T$ and $l_T(T) = -c / \lambda_L$, and let $t_L$ be the largest maximizer of $\hat V$ on $\{0, \dots, \bar T\}$, the low type's second-best stopping time. Then $t_L \in \{0, \bar T\}$: the low type is either excluded or experiments for the efficient length $\bar T$.

## Proof sketch

A direct computation gives, for $0 \le T < \bar T$,

$$
\hat V(T + 1) - \hat V(T) = \delta^{T+1} \Big[ (1 - \mu_0)(1 - \lambda_L)^T (\lambda_L - c) - \mu_0 \frac{c}{\lambda_L} (1 - \lambda_H)^T (\lambda_H - \lambda_L) \Big],
$$

which is positive exactly when $\big((1 - \lambda_L)/(1 - \lambda_H)\big)^T$ exceeds the constant

$$
\mu_0 c (\lambda_H - \lambda_L) / \big((1 - \mu_0)(\lambda_L - c)\lambda_L\big).
$$

The left-hand side is strictly increasing in $T$, so the increments are negative up to some point and positive afterwards. Hence $\hat V$ attains its maximum on $\{0, \dots, \bar T\}$ at $0$ or at $\bar T$, and the largest maximizer is one of them.

## Depends on

- [First best when effort or ability is observable](first-best-when-effort-or-ability-is-observable.md)
- [Second-best stopping times in experimentation](second-best-stopping-times-in-experimentation.md)

## Proof depends on

- [Optimal experimentation contracts when the high type's efficient experimentation is longer](optimal-experimentation-contracts-when-the-high-type-experiments-longer.md)

## Sources

- M. Halac, N. Kartik and Q. Liu, "Optimal contracts for experimentation", *Review of Economic Studies* 83(3) (2016), 1040–1091, <https://doi.org/10.1093/restud/rdw013>: Section 7.3 and the Supplementary Appendix (Section D.6), where the source states that the method of Theorem 3 applies without learning, with the low type's penalties and objective as above, and selects the largest maximizer. The identification of the low type's second-best stopping time with the maximizer of $\hat V$ follows that method, and the proof sketch above follows the computation in Section D.6. Notation: this page writes $t_L$ for the low type's second-best stopping time; the source writes $\bar t^L$. Read in the authors' accepted manuscript (Warwick Research Archive Portal record 81646, dated January 13, 2016).
