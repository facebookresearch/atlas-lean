# Via-Lande evolution of phenotypic plasticity

A trait expressed in two environments with frequencies $q_1,q_2$ evolves under its two-by-two genetic covariance matrix; when that matrix is positive definite and dominated by the phenotypic one, both environment-specific means converge to their optima.

Let the trait expressed in environments 1 and 2 be $z=A+R$ with additive genetic values $A$ and residuals $R$ independent of $A$, both normal, so that $\operatorname{Cov}(A,z)=G$ and $P=\operatorname{Var}z=G+\operatorname{Var}R$ with $G$ positive definite; let environment $j$ occur with frequency $q_j>0$, $q_1+q_2=1$, under soft selection with Gaussian fitness $\exp(-(z_j-\theta_j)^2/(2\omega_j^2))$, $\omega_j^2>0$, and let $G,P$ be constant.

**Theorem (Via and Lande, 1985).** Under the hypotheses above, with $Q=\operatorname{diag}(q_1,q_2)$ and $D=\operatorname{diag}\bigl(1/(\omega_1^2+P_{11}),1/(\omega_2^2+P_{22})\bigr)$,

$$
\bar z(t+1)-\bar z(t)=G\,Q\,D\,\bigl(\theta-\bar z(t)\bigr),
$$

and the eigenvalues of $GQD$ lie in $(0,1)$, so $\bar z(t)\to\theta$ geometrically from every start and the optimal reaction norm evolves. Along each eigendirection the rate is the corresponding eigenvalue; a cross-environment genetic correlation slows evolution in some directions and speeds it in others.

## Depends on

None.

## Proof depends on

- [Lande's multivariate response, genetic-covariance form](../../lande-s-selection-gradient/selected-shift-breeding-eq-genetic-cov.md)
- [Lande's equation for multivariate traits](../../lande-s-selection-gradient/selection-differential-mv-eq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Character-state model and soft selection across environments.
2. Multivariate response with cross-environment genetic covariance.
3. Equilibrium and convergence analysis when G is nonsingular.

## Sources

- [S. Via and R. Lande, *Genotype-environment interaction and the evolution of phenotypic plasticity*, Evolution 39 (1985), 505-522](https://doi.org/10.1111/j.1558-5646.1985.tb00391.x)
