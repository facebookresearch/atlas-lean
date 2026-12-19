# Surjectivity of the fixed-support softmax

Let $J$ be a nonempty subset of a finite action set $Y$. For logits $s\in\mathbb R^J$, let $\pi_s$ be the [softmax policy](../../../natural-policy-gradient/softmax.md) on $J$, assigning $e^{s(y)}/\sum_{z\in J}e^{s(z)}$ to $y\in J$ and zero to each $y\notin J$.

For every probability distribution $\pi$ on $Y$ with support exactly $J$, there is a vector $s\in\mathbb R^J$ such that $\pi_s(y)=\pi(y)$ for every $y\in Y$.

## Depends on

- [Softmax policy](../../../natural-policy-gradient/softmax.md)

## Proof depends on

None.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2: the parametrization preceding (14) and its surjectivity following (15).
