# Lifting a local IPO minimum to logits

Fix a context and a finite action set $Y$. Let the behavior and reference policies have common support $J$, and give the set $\Pi$ of policies with support exactly $J$ its relative Euclidean topology. Fix the pairwise preference probabilities and a temperature $\tau>0$. Let $L$ be the [IPO root-finding loss](../identity-preference-optimization-loss.md), and let $F(s)=L(\pi_s)$ for the [softmax policy in logit coordinates](loss-in-logits.md) on $J$, extended by zero on $Y\setminus J$.

If $\pi\in\Pi$ is a local minimizer of $L$ on $\Pi$, its set of logit representatives

$$
\{s\in\mathbb R^J:\pi_s=\pi\}
$$

is nonempty and consists only of local minimizers of $F$ on $\mathbb R^J$.

## Depends on

- [Identity preference optimization loss](../identity-preference-optimization-loss.md)
- [The IPO loss in logit coordinates](loss-in-logits.md)

## Proof depends on

- [Continuity of the fixed-support softmax](softmax-continuous.md)
- [Surjectivity of the fixed-support softmax](softmax-surjective.md)

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2, the local-minimum argument following equation (15).
