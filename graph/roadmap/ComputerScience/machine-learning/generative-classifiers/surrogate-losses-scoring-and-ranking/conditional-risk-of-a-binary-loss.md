# Conditional risk of a binary loss

Let $Y=\{-1,1\}$ be the labels and $V$ the prediction set. A binary loss is a function $\ell:Y\times V\to\mathbb R$, read as the penalty $\ell(y,v)$ for predicting $v$ when the label is $y$. Write $\ell_y(v)=\ell(y,v)$ for its two partial losses.

At probability $\eta\in[0,1]$ of label $1$, the conditional risk of a prediction $v\in V$ is

$$
L(\eta,v)=\eta\ell_1(v)+(1-\eta)\ell_{-1}(v).
$$

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Conditional surrogate risk](../../supervised-learning/classification-calibrated-losses/cond-risk.md)

## Sources

- M. D. Reid and R. C. Williamson, [*Composite Binary Losses*](https://jmlr.org/papers/volume11/reid10a/reid10a.pdf), Journal of Machine Learning Research 11 (2010), §§2–2.1, pp. 2389–2390 (loss, partial losses and conditional risk); §3.2, Theorem 1, p. 2391 and §4, p. 2396 (real-valued formulation).
