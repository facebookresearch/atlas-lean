# Rothenberg theorem: local identifiability is equivalent to nonsingularity of the Fisher information matrix

For a regular parametric model, a parameter value is locally identifiable exactly when the Fisher information matrix there is nonsingular, provided the information matrix has constant rank nearby.

Let $\{f(y;\theta):\theta\in\Theta\}$ be densities with respect to a common measure, $\Theta\subseteq\mathbb R^k$ open, with the support of $f(\cdot;\theta)$ independent of $\theta$, $\log f$ continuously differentiable in $\theta$, and information matrix $I(\theta)=\mathbb E_\theta\bigl[\nabla_\theta\log f\,\nabla_\theta\log f^{\top}\bigr]$ finite and continuous in $\theta$. A point $\theta_0$ is locally identifiable if it has a neighbourhood containing no other $\theta$ with $f(\cdot;\theta)=f(\cdot;\theta_0)$ almost everywhere. Let $\theta_0$ be a regular point of $I$, meaning that $I(\theta)$ has constant rank on a neighbourhood of $\theta_0$.

**Theorem (Rothenberg, 1971).** Under the hypotheses above, $\theta_0$ is locally identifiable if and only if $I(\theta_0)$ is nonsingular:

$$
\theta_0\ \text{locally identifiable}\iff\det I(\theta_0)\ne0 .
$$

Without the regular-point hypothesis, nonsingularity is still sufficient but not necessary. For models defined by exact restrictions $\psi(\theta)=0$ together with a reduced-form parameter, local identifiability at a regular point is equivalent to full column rank of the Jacobian of the restriction map.

## Depends on

None.

## Proof depends on

- [Constant rank theorem](../../../../Analysis/calculus-in-normed-spaces/constant-rank-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Global and local identifiability of parametric families.
2. Regularity assumptions and the information matrix as the expected outer product of scores.
3. Constant rank theorem: rank deficiency yields a curve of observationally equivalent parameters through a regular point.
4. Sufficiency via Kullback-Leibler separation; the Jacobian criterion for restricted models.

## Sources

- [T. J. Rothenberg, *Identification in parametric models*, Econometrica 39(3) (1971), 577-591.](https://doi.org/10.2307/1913267)
