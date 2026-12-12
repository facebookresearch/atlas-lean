# The flat directions of the IPO quadratic

Let $\mu$ be a probability distribution on a finite action set and $J=\{y:\mu(y)>0\}$ its support. The homogeneous quadratic part of the [IPO loss in logit coordinates](loss-in-logits.md) is the weighted sum of squared differences

$$
Q(v)=\sum_{y,z\in J}\mu(y)\mu(z)\bigl(v(y)-v(z)\bigr)^2,
\qquad v\in\mathbb R^J.
$$

Then $Q(v)=0$ if and only if there is a real number $c$ such that $v(y)=c$ for every $y\in J$. This includes singleton supports, on which every logit vector is constant.

## Depends on

- [The IPO loss in logit coordinates](loss-in-logits.md)

## Proof depends on

None.

## Sources

- M. Gheshlaghi Azar et al., [*A General Theoretical Paradigm to Understand Learning from Human Preferences*](https://proceedings.mlr.press/v238/gheshlaghi-azar24a.html), AISTATS 2024, PMLR 238, §5.1, proof of Theorem 2, equation (15) and the paragraph identifying the constant direction.
