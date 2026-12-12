# Unified framework for M-estimators with decomposable regularizers

Regularized M-estimators with a decomposable regularizer and a loss satisfying restricted strong convexity obey a single error bound covering sparse, group-sparse and low-rank estimation.

Let $\mathcal{L}_n$ be a convex differentiable loss on $\mathbb{R}^p$, $\mathcal{R}$ a norm with dual norm $\mathcal{R}^*$, decomposable with respect to subspaces $\mathcal{M} \subseteq \overline{\mathcal{M}}$: $\mathcal{R}(\theta + \gamma) = \mathcal{R}(\theta) + \mathcal{R}(\gamma)$ for $\theta \in \mathcal{M}$, $\gamma \in \overline{\mathcal{M}}^\perp$. Let $\Psi(\overline{\mathcal{M}}) = \sup_{u \in \overline{\mathcal{M}}\setminus\{0\}}\mathcal{R}(u)/\|u\|$, with $\Psi(\{0\}) := 0$, and $\mathbb{C} = \{\Delta : \mathcal{R}(\Delta_{\overline{\mathcal{M}}^\perp}) \le 3\mathcal{R}(\Delta_{\overline{\mathcal{M}}}) + 4\mathcal{R}(\theta^\star_{\mathcal{M}^\perp})\}$. Assume restricted strong convexity: $\mathcal{L}_n(\theta^\star + \Delta) - \mathcal{L}_n(\theta^\star) - \langle\nabla\mathcal{L}_n(\theta^\star), \Delta\rangle \ge \kappa\|\Delta\|^2 - \tau^2$ for all $\Delta \in \mathbb{C}$, with $\kappa > 0$, $\tau \ge 0$.

**Theorem (Negahban-Ravikumar-Wainwright-Yu).** If $\lambda_n > 0$ and $\lambda_n \ge 2\mathcal{R}^*(\nabla\mathcal{L}_n(\theta^\star))$, then every minimizer $\hat\theta$ of $\mathcal{L}_n(\theta) + \lambda_n\mathcal{R}(\theta)$ satisfies

$$
\|\hat\theta - \theta^\star\|^2 \le 9\frac{\lambda_n^2}{\kappa^2}\Psi^2(\overline{\mathcal{M}}) + \frac{\lambda_n}{\kappa}4\mathcal{R}(\theta^\star_{\mathcal{M}^\perp}) + \frac{2\tau^2}{\kappa} .
$$

Specializations (Lasso, group Lasso, nuclear norm, generalized linear models) give model-specific rates under the conditions verified in the source for each model.

## Expansion

The condition on $\lambda_n$ and decomposability force the error $\Delta = \hat\theta - \theta^\star$ into the cone $\{\mathcal{R}(\Delta_{\bar{\mathcal{M}}^\perp}) \le 3\mathcal{R}(\Delta_{\bar{\mathcal{M}}}) + 4\mathcal{R}(\theta^\star_{\mathcal{M}^\perp})\}$; on this cone restricted strong convexity lower-bounds the excess loss by $\kappa\|\Delta\|^2 - \tau^2$, while the optimality inequality upper-bounds it by $\frac{3}{2}\lambda_n\Psi(\bar{\mathcal{M}})\|\Delta\|$ plus the approximation term, and solving the quadratic gives the bound. A good expansion adds pages for decomposability, the cone lemma and verification of restricted strong convexity for Gaussian designs.

## Depends on

- [Lagrangian Lasso objective](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-objective.md)
- [Restricted eigenvalue condition](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/restricted-eigenvalue.md)
- [Nuclear norm](../../../../../Analysis/approximation-theory/low-rank-matrix-recovery/nuclear-norm.md)

## Proof depends on

- [Basic inequality for the Lagrangian Lasso](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/lasso-basic-inequality.md)
- [Restricted eigenvalue condition](../../../../../Probability/linear-models-multivariate/lasso-error-bounds-under-restricted-eigenvalues/restricted-eigenvalue.md)
- [Duality of the spectral and nuclear norms](../../../../../LinearAlgebra/matrix-decompositions/singular-value-decomposition/duality-of-the-spectral-and-nuclear-norms/spectral-norm-dual-nuclear-norm.md)

## Sources

- Sahand N. Negahban, Pradeep Ravikumar, Martin J. Wainwright, Bin Yu, *A unified framework for high-dimensional analysis of M-estimators with decomposable regularizers*, Statistical Science 27(4) (2012), Theorem 1 and Corollaries 2-5 (unified error bound and its consequences). <https://doi.org/10.1214/12-sts400>
