# Henderson's theorem on BLUP under selection

If selection is based on linear functions of the records that are invariant to the fixed effects, the solutions of the mixed-model equations from all data remain best linear unbiased estimators and predictors after selection.

Let $y=X\beta+Zu+e$ with $u\sim N(0,G)$, $e\sim N(0,R)$ independent, $G,R$ positive definite and known, let selection act on $L^\top y$ with $L^\top X=0$, and let all records used for selection be included in $y$.

**Theorem (Henderson, 1975).** Under the hypotheses above, conditional on selection the solutions $(\hat\beta,\hat u)$ of

$$
\begin{pmatrix}X^\top R^{-1}X & X^\top R^{-1}Z\\ Z^\top R^{-1}X & Z^\top R^{-1}Z+G^{-1}\end{pmatrix}\begin{pmatrix}\hat\beta\\ \hat u\end{pmatrix}=\begin{pmatrix}X^\top R^{-1}y\\ Z^\top R^{-1}y\end{pmatrix}
$$

remain the best linear unbiased estimator of estimable $K^\top\beta$ and the best linear unbiased predictor of $u$.

## Depends on

None.

## Proof depends on

- [Henderson's mixed-model equations](../../../../Probability/linear-models-multivariate/generalized-least-squares/is-mmesolution-iff.md)
- [Minimality of the best linear unbiased predictor](../../../../Probability/linear-models-multivariate/generalized-least-squares/blup-mse-minimality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Selection models defined by linear functions L'y.
2. Conditional moments under Gaussian selection.
3. Invariance of BLUE/BLUP from the mixed-model equations.

## Sources

- [C. R. Henderson, *Best linear unbiased estimation and prediction under a selection model*, Biometrics 31 (1975), 423-447](https://doi.org/10.2307/2529430)
