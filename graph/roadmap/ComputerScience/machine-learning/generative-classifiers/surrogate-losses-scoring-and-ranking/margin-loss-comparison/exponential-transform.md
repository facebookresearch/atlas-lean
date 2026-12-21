# The psi-transform of the exponential loss

For the exponential loss $\phi(\alpha)=e^{-\alpha}$ on $\mathbb R$, the optimal conditional risk $H$ and the psi-transform $\psi$ are given by

$$
H(\eta)=2\sqrt{\eta(1-\eta)},\qquad \psi(\theta)=1-\sqrt{1-\theta^2}
$$

for $0\le\eta\le 1$ and $-1\le\theta\le 1$. At $\eta=0$ and $\eta=1$ the zero value of $H$ is an infimum, not a minimum over real scores.

## Depends on

- [Conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/cond-risk.md)
- [Optimal conditional surrogate risk](../../../supervised-learning/classification-calibrated-losses/opt-risk.md)
- [The psi-transform of a margin loss](psi-transform.md)

## Proof depends on

- [The psi-transform for a convex calibrated loss](convex-calibrated-transform.md)
- [Convex losses with negative slope at 0 are classification-calibrated](../../../supervised-learning/classification-calibrated-losses/is-classification-calibrated-of-has-deri.md)
- [Convexity of the real exponential](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/convex-on-exp.md)
- [Real logarithm](../../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Sources

- P. L. Bartlett, M. I. Jordan and J. D. McAuliffe, [*Convexity, Classification, and Risk Bounds*](https://www.stat.berkeley.edu/~bartlett/papers/bjm-ccrb-05.pdf), authors’ version of 1 July 2005, §2.2, Example 1, pp. 9–11 (conditional infimum and endpoint behaviour), and §2.4, Example 2, p. 17 (transform). Journal of the American Statistical Association 101 (2006), 138–156 (not read; unverified).
