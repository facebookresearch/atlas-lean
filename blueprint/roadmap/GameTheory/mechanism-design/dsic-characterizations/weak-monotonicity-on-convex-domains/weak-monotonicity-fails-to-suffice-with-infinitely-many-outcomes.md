# Weak monotonicity fails to suffice with infinitely many outcomes

Finiteness of the range cannot be dropped from [the single player theorem](nonnegative-two-cycles-imply-nonnegative-cycles-on-convex-domains.md). Let $M$ be a non-singular, positive semidefinite $n \times n$ matrix with distinct indices $i_1, \dots, i_k$ satisfying

$$
\sum_{j=1}^{k-1} \big( M(i_j, i_j) - M(i_j, i_{j+1}) \big) + \big( M(i_k, i_k) - M(i_k, i_1) \big) < 0.
$$

Let the outcomes be the simplex $S_n$, and let $f$ map $y_\lambda$ to $\lambda$ on the convex domain $\{ y_\lambda : \lambda \in S_n \}$, where $y_\lambda(\alpha) = \lambda^{\mathsf T} M \alpha$. Then $\delta_{\lambda\mu} = \lambda^{\mathsf T} M (\lambda - \mu)$, every two-cycle has weight $(\lambda - \mu)^{\mathsf T} M (\lambda - \mu) \ge 0$, and the cycle through the basis vectors $e_{i_1}, \dots, e_{i_k}$ has negative weight, so $f$ is weakly monotone but not truthful.

## Depends on

- [Outcome graphs of social choice functions](outcome-graphs-of-social-choice-functions.md)

## Proof depends on

- [Truthfulness is decided by local subfunctions](truthfulness-is-decided-by-local-subfunctions.md)

## Sources

- Michael Saks and Lan Yu, "Weak Monotonicity Suffices for Truthfulness on Convex Domains", Proceedings of the 6th ACM Conference on Electronic Commerce (EC 2005), 286–293, doi:10.1145/1064009.1064040, Section 7, the second example (p. 292).
