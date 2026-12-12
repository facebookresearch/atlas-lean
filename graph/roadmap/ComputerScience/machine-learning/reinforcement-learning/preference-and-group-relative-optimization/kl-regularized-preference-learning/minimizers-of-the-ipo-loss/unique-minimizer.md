# The unique local and global IPO minimizer

Fix a context and a finite action set $Y$. Suppose the behavior policy $\mu$ and the reference policy $\pi_{\mathrm{ref}}$ have the same support $J$. Let $\Pi$ be the set of probability distributions on $Y$ with support exactly $J$, with the relative Euclidean topology. Fix a temperature $\tau>0$ and write $p_y=\mathbb E_{z\sim\mu}[p^*(y\succ z)]$ for the probability that $y$ is preferred to a draw from $\mu$. The maximizer of the [IPO objective](../psi-preference-optimization.md) is

$$
\pi^*(y)=\frac{\pi_{\mathrm{ref}}(y)\exp(p_y/\tau)}{\sum_{z\in Y}\pi_{\mathrm{ref}}(z)\exp(p_z/\tau)}.
$$

For the [IPO root-finding loss](../identity-preference-optimization-loss.md) $L$ restricted to $\Pi$, the set of local minimizers and the set of global minimizers are both $\{\pi^*\}$.

## Depends on

- [Identity preference optimization loss](../identity-preference-optimization-loss.md)
- [Ψ-preference optimization](../psi-preference-optimization.md)

## Proof depends on

- [The IPO optimizer has zero root-finding loss](zero-loss.md)
- [Lifting a local IPO minimum to logits](lift-local-minimum.md)
- [Convexity of the IPO loss in logits](convex-in-logits.md)
- [A local minimum of a convex function is global](../../../../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/local-minimum-is-global.md)
- [The flat directions of the IPO quadratic](flat-directions.md)
- [Constant shifts preserve the softmax policy](../../../../../../Analysis/special-functions/elementary-transcendental-functions/log-sum-exp-softmax-and-softplus/constant-shifts.md)

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, Theorem 2 and its proof; equations (8)–(9) give the objective and its optimizer.
- The proof uses the fact that a [local minimum of a convex function is global](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Extrema.lean#L82 "IsMinOn.of_isLocalMin_of_convex_univ") in logit space.
