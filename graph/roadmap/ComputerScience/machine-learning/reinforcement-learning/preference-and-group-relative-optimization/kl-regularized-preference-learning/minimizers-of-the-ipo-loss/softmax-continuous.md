# Continuity of the fixed-support softmax

Let $Y$ be a finite action set and $J$ a nonempty subset. Give the set $\Pi_J$ of probability distributions on $Y$ with support exactly $J$ the subspace topology from $\mathbb R^Y$. For $s\in\mathbb R^J$, write $\pi_s$ for the [softmax policy](../../../natural-policy-gradient/softmax.md) on $J$ extended by zero:

$$
\pi_s(y)=\frac{e^{s(y)}}{\sum_{z\in J}e^{s(z)}}\quad(y\in J),\qquad
\pi_s(y)=0\quad(y\notin J).
$$

The map $s\mapsto\pi_s$ from $\mathbb R^J$ with its Euclidean topology to $\Pi_J$ is continuous.

## Depends on

- [Softmax policy](../../../natural-policy-gradient/softmax.md)

## Proof depends on

None.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2: the parametrization preceding (14) and its continuity following (15).
