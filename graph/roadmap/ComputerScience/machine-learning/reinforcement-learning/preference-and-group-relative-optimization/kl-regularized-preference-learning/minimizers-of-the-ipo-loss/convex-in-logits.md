# Convexity of the IPO loss in logits

Fix a context, a finite action set, preference probabilities on pairs of actions, and a temperature $\tau>0$. Let $J$ be the common support of the behavior and reference policies. For $s\in\mathbb R^J$, let $F(s)=L(\pi_s)$ be the [IPO root-finding loss in logit coordinates](loss-in-logits.md), where $\pi_s$ is the softmax on $J$ extended by zero outside $J$.

Then $F$ is convex on $\mathbb R^J$: for all $s,t\in\mathbb R^J$ and $0\leq\lambda\leq1$,

$$
F((1-\lambda)s+\lambda t)\leq(1-\lambda)F(s)+\lambda F(t).
$$

## Depends on

- [The IPO loss in logit coordinates](loss-in-logits.md)

## Proof depends on

None beyond the sum-of-squares expression in logit coordinates.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2, equations (14)–(15) and the convexity conclusion immediately following (15).
