# Constant shifts preserve the softmax policy

Let $J$ be a nonempty subset of a finite action set $Y$, and let $s\colon J\to\mathbb R$. Define the [softmax policy](../../../natural-policy-gradient/softmax.md) on $J$ by

$$
\pi_s(y)=\frac{\exp(s(y))}{\sum_{z\in J}\exp(s(z))}\quad(y\in J),
\qquad \pi_s(y)=0\quad(y\notin J).
$$

For every $c\in\mathbb R$, replacing $s$ by the function $s+c$ with $(s+c)(y)=s(y)+c$ gives the same policy: $\pi_{s+c}=\pi_s$ on $Y$.

## Depends on

- [Softmax policy](../../../natural-policy-gradient/softmax.md)

## Proof depends on

None.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2, the displayed softmax identity after equation (15).
