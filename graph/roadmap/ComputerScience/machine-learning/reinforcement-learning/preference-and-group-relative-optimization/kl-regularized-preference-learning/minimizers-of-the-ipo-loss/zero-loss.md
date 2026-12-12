# The IPO optimizer has zero root-finding loss

Fix a context and a finite action set $Y$. Let $\mu$ and $\pi_{\mathrm{ref}}$ be probability distributions on $Y$ with common support $J$, and let $\tau>0$. Write $p_y=\mathbb E_{z\sim\mu}[p^*(y\succ z)]$ for the mean probability that $y$ is preferred to a draw from $\mu$. The maximizer of the [IPO objective](../psi-preference-optimization.md) is the policy

$$
\pi^*(y)=\frac{\pi_{\mathrm{ref}}(y)\exp(p_y/\tau)}{\sum_{z\in Y}\pi_{\mathrm{ref}}(z)\exp(p_z/\tau)}.
$$

For the [IPO root-finding loss](../identity-preference-optimization-loss.md), which averages the squared residual over two independent draws from $\mu$, one has $L(\pi^*)=0$.

## Depends on

- [Identity preference optimization loss](../identity-preference-optimization-loss.md)
- [Ψ-preference optimization](../psi-preference-optimization.md)

## Proof depends on

- [Optimal policy of KL-regularized reward maximization](../optimal-policy-of-kl-regularized-rewards.md)

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, equations (9)–(13) and the first paragraph of the proof of Theorem 2.
