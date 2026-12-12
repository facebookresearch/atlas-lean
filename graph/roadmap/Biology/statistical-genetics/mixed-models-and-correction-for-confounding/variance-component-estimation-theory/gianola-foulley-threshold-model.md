# Gianola-Foulley threshold model for ordered categorical traits

For ordered categorical traits from thresholds on a normal liability with mixed-model structure, the joint posterior mode solves equations whose Newton iterations take the form of Henderson's mixed-model equations with working variables.

Let liability $\ell=X\beta+Zu+e$ with $u\sim N(0,G\sigma_u^2)$, $G$ positive definite, $\sigma_u^2>0$ known, $e\sim N(0,I)$, let categories $1,\dots,C$ be observed when $\ell$ falls between thresholds $-\infty=\tau_0<\tau_1<\dots<\tau_C=\infty$, fix $\tau_1=0$ to identify location ($X$ without intercept, full column rank), use flat priors on $\beta$ and $\tau_2,\dots,\tau_{C-1}$, and assume the joint posterior is proper with an interior mode (for instance every category is observed and there is no separation).

**Theorem (Gianola and Foulley, 1983).** Under the hypotheses above every interior mode of the joint posterior of $(\tau,\beta,u)$ is a fixed point of the Newton–Raphson (Fisher-scoring) iteration

$$
\begin{pmatrix}X^\top WX & X^\top WZ\\ Z^\top WX & Z^\top WZ+G^{-1}/\sigma_u^2\end{pmatrix}\begin{pmatrix}\Delta\beta\\ \Delta u\end{pmatrix}=\begin{pmatrix}X^\top v\\ Z^\top v-G^{-1}u/\sigma_u^2\end{pmatrix},
$$

with diagonal weights $W$ and working residuals $v$ from the probit likelihood, together with threshold updates.

## Depends on

None.

## Proof depends on

- [Henderson's mixed-model equations](../../../../Probability/linear-models-multivariate/generalized-least-squares/is-mmesolution-iff.md)
- [Minimality of the best linear unbiased predictor](../../../../Probability/linear-models-multivariate/generalized-least-squares/blup-mse-minimality.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Liability model with thresholds and mixed effects.
2. Posterior density and its mode equations.
3. Iteratively reweighted mixed-model equations.

## Sources

- [D. Gianola and J. L. Foulley, *Sire evaluation for ordered categorical data with a threshold model*, Genetique Selection Evolution 15 (1983), 201-224](https://doi.org/10.1186/1297-9686-15-2-201)
