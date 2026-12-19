# The psi-transform of the hinge loss

For the hinge loss $\phi(\alpha)=\max\{1-\alpha,0\}$ on $\mathbb R$, the optimal conditional risk $H$ and the psi-transform $\psi$ are given by

$$
H(\eta)=2\min\{\eta,1-\eta\},\qquad \psi(\theta)=|\theta|
$$

for $0\le\eta\le 1$ and $-1\le\theta\le 1$.

## Depends on

- [Optimal conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/opt-risk.md)
- [The psi-transform of a margin loss](psi-transform.md)

## Proof depends on

- [Conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [The psi-transform for a convex calibrated loss](convex-calibrated-transform.md)
- [Convex losses with negative slope at 0 are classification-calibrated](../../../supervised-learning/classification-calibrated-losses/is-classification-calibrated-of-has-deri.md)

## Sources

- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, [*Convexity, Classification, and Risk Bounds*](https://www.stat.berkeley.edu/~bartlett/papers/bjm-ccrb-05.pdf), authors’ version of 1 July 2005, §2.4, Example 4, pp. 19–20 (hinge loss, including both endpoints). Journal of the American Statistical Association 101 (2006), 138–156 (not read; unverified).
