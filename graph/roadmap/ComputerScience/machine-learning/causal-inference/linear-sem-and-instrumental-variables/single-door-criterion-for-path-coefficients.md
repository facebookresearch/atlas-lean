# Single-door criterion for identifying a path coefficient in linear SEMs

In a linear structural equation model with nonsingular regressor covariance, a path coefficient is identified as a partial regression coefficient whenever some set of non-descendants of the outcome d-separates the two variables once their direct edge is deleted.

**Theorem (single-door criterion).** Let $G$ be the path diagram of a linear SEM $X_j=\sum_{k\in\operatorname{pa}(j)}\alpha_{kj}X_k+\varepsilon_j$ with errors whose covariance is supported on the bidirected edges of $G$, and let $X\to Y$ be an edge with coefficient $\alpha$. Let $G_\alpha$ be $G$ with the edge $X\to Y$ removed. If $Z\subseteq V\setminus\{X,Y\}$ contains no descendant of $Y$ and $Z$ d-separates $X$ and $Y$ in $G_\alpha$, then $\alpha$ is identified and

$$
\alpha=r_{YX\cdot Z},
$$

the coefficient of $X$ in the population least-squares regression of $Y$ on $(X,Z)$, provided the covariance matrix of $(X,Z)$ is nonsingular. If $Z$ contains a descendant of $Y$ or fails to d-separate $X$ and $Y$ in $G_\alpha$, the equality fails for some parameter values.

## Expansion

In $G_\alpha$, $Y-\alpha X$ is a linear function of the parents of $Y$ other than $X$ and its error; d-separation of $X$ and $Y$ by $Z$ in $G_\alpha$ makes $Y-\alpha X$ uncorrelated with $X$ given $Z$ in the linear sense, so the partial regression coefficient equals $\alpha$. A good expansion adds pages for path diagrams, partial regression coefficients, and the linear-algebraic reading of d-separation as vanishing partial covariance.

## Depends on

- [Recursive linear structural equations have a unique solution](../finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [The back-door adjustment](../../probabilistic-graphical-models/causal-bayesian-networks/backdoor-adjustment.md)

## Proof depends on

- [Recursive linear structural equations have a unique solution](../finite-node-linear-structural-equation-models-an/eq-solve-iff.md)
- [d-separation](../../probabilistic-graphical-models/causal-bayesian-networks/dseparated.md)
- [Partial correlation from the precision matrix](../../../../Probability/linear-models-multivariate/gaussian-graphical-models/partial-correlation-eq.md)

## Sources

- J. Pearl, *Causality: Models, Reasoning, and Inference (2nd ed.)*, Cambridge University Press, 2009. Theorem 5.3.1 (single-door criterion), Section 5.3. <https://doi.org/10.1017/CBO9780511803161>
