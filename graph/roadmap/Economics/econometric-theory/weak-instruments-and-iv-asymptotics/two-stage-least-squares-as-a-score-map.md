# Two-stage least squares as a score map

For $n\ge 1$, take $Z\in\mathbb R^{n\times m}$ with $m\ge 1$, $X=ZC/\sqrt n+V$ and $Y=X\beta_0+\varepsilon$, with $C\in\mathbb R^m$, $\beta_0\in\mathbb R$ fixed and $V,\varepsilon\in\mathbb R^n$. Use the scalar two-stage least squares estimator, setting it to zero if either inverse fails. Put

$$
A_n=Z^\top Z/n,\qquad (u_n,w_n)=n^{-1/2}(Z^\top\varepsilon,Z^\top V).
$$

For $h=AC+w$, define $g(A,u,w)=h^\top A^{-1}u/(h^\top A^{-1}h)$ when $A$ is invertible and the denominator is nonzero, and $g(A,u,w)=-\beta_0$ otherwise. Then

$$
n^{-1/2}Z^\top X=A_nC+w_n,\qquad \hat\beta-\beta_0=g(A_n,u_n,w_n).
$$

If $A_n\to Q$ in probability for a fixed positive definite $Q$, $(u_n,w_n)\Rightarrow(U,W)$ and $\Pr(QC+W=0)=0$, then

$$
(n^{-1/2}Z^\top X,\hat\beta-\beta_0)\Rightarrow(QC+W,g(Q,U,W)).
$$

No rank condition is required at finite sample sizes.

## Depends on

- [Linear instrumental-variables model and two-stage least squares estimator](linear-iv-model-and-2sls-estimator.md): only the sample formula is used.
- [Positive definite matrix](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def.md)
- [Convergence in distribution](../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [Convergence in probability](../../../Probability/convergence-of-measures/convergence-in-probability/tendsto-in-measure-iff-tendsto-measure-a.md): apply the scalar criterion to the norm of the difference.

## Proof depends on

- Joint Slutsky theorem for adjoining a constant limit (Mathlib, `MeasureTheory.TendstoInDistribution.prodMk_of_tendstoInMeasure_const`).
- [The inverse of a positive definite matrix is positive definite](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/pos-def-inv.md): positivity of the limiting inverse quadratic form on nonzero vectors.
- [Continuous mapping theorem on a Polish space](../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md): the score pair and the sample second-moment matrix as a single argument of the ratio map.

## Expansion

Implement the map on the open set of invertible matrices with nonzero denominator, then extend by the prescribed error on its complement. For samples on different spaces, prove the joint convergence using bounded continuous test functions.

## Sources

Derived here. For the weak-instrument setting see Douglas Staiger and James H. Stock, *Instrumental Variables Regression with Weak Instruments*, Econometrica 65(3) (1997), §3, Theorem 1, pp. 560–564.
