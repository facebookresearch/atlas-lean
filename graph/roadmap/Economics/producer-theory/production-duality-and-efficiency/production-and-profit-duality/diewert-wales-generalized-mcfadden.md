# Diewert-Wales generalized McFadden cost function

The generalized McFadden unit cost function can be made globally concave in prices by a positive semidefinite reparametrization of its quadratic part while remaining flexible, so it can match any local second-order behavior of a concave linearly homogeneous cost function.

**Setting.** Fix $w\in\mathbb{R}^n_{++}$, a reference weight vector $\theta\in\mathbb{R}^n_+$ with $\theta\cdot w^*>0$ at a reference point $w^*\in\mathbb{R}^n_{++}$, a vector $b\in\mathbb{R}^n$ and a symmetric $n\times n$ matrix $S$ with $Sw^*=0$. The generalized McFadden unit cost function is

$$
c(w)=b\cdot w+\frac{1}{2}\,\frac{w^\top Sw}{\theta\cdot w}.
$$

**Theorem (Diewert and Wales 1987).**

1. $c$ is positively linearly homogeneous on $\{w\in\mathbb{R}^n_{++}:\theta\cdot w>0\}$.
2. $c$ is globally concave on that domain iff $S$ is negative semidefinite; any negative semidefinite $S$ can be written as $S=-AA^\top$ with $A$ lower triangular.
3. Flexibility: for any twice differentiable, linearly homogeneous, concave $c^0$ at $w^*$, there exist $b$ and a negative semidefinite $S$ with $Sw^*=0$ such that $c$ and $c^0$ have equal value, gradient and Hessian at $w^*$.

## Expansion

- Homogeneity is immediate since numerator and denominator of the quadratic term are homogeneous of degrees two and one.
- Concavity: the Hessian of $w^\top Sw/(\theta\cdot w)$ is a congruence transform of $S$ by a projection, so it is negative semidefinite iff $S$ is.
- Flexibility: the Hessian of $c^0$ at $w^*$ is negative semidefinite with $w^*$ in its kernel, so it can be matched by such an $S$, and $b$ is then fixed by the gradient.

## Depends on

None.

## Proof depends on

None.

## Sources

- Diewert and Wales (1987), Flexible functional forms and global curvature conditions, Econometrica 55(1), 43-68: [doi:10.2307/1911156](https://doi.org/10.2307/1911156)
