# Constant shifts preserve the softmax policy

Let $J$ be a finite index set, let $s\colon J\to\mathbb R$ be a vector of scores, and let $c\in\mathbb R$. Write $s+c$ for the vector with entries $s(j)+c$. For each $i\in J$, the softmax probability is unchanged by shifting every score:

$$
\operatorname{softmax}(s+c)_i=\operatorname{softmax}(s)_i,
\qquad \operatorname{softmax}(s)_i=\frac{\exp(s(i))}{\sum_{j\in J}\exp(s(j))}.
$$

For $J=\varnothing$ there is no coordinate $i$ and the assertion is vacuous.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2, the displayed identity after equation (15) on the support of the behavior policy.
