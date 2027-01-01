# Diewert generalized Leontief duality

The generalized Leontief unit cost function is a flexible functional form: it can match any value, gradient and Hessian of a linearly homogeneous cost function at a point, and with nonnegative coefficients it is a valid cost function dual to a well-behaved technology.

**Setting.** For $w\in\mathbb{R}^n_{++}$ and a symmetric matrix $B=(b_{ij})$, define

$$
c(w)=\sum_{i=1}^n\sum_{j=1}^n b_{ij}\,w_i^{1/2}w_j^{1/2}.
$$

The proposed constant-returns cost form is $C(w,y)=y\,c(w)$.

**Theorem (Diewert 1971).**

1. If $b_{ij}\ge 0$ for all $i\neq j$ and $c(w)>0$ with $\nabla c(w)\ge 0$ on $\mathbb{R}^n_{++}$, then $c$ is positively linearly homogeneous, nondecreasing and concave, hence the unit cost function of a unique closed convex constant-returns technology with free disposal of inputs and nonnegative outputs, with input demands $x_i=y\,\partial c/\partial w_i=y\sum_j b_{ij}(w_j/w_i)^{1/2}$.
2. Flexibility: for any $w^0\in\mathbb{R}^n_{++}$ and any twice differentiable linearly homogeneous $c^0$, there is a symmetric $B$ with $c(w^0)=c^0(w^0)$, $\nabla c(w^0)=\nabla c^0(w^0)$ and $\nabla^2c(w^0)=\nabla^2c^0(w^0)$.
3. The diagonal case $b_{ij}=0$ for $i\neq j$ gives the linear form $c(w)=\sum_i b_{ii}w_i$. If all $b_{ii}\ge0$ and at least one is positive, this is the fixed-coefficient Leontief cost, with $b_{ii}$ the amount of input $i$ per unit of output.

## Depends on

None.

## Proof depends on

None.

## Sources

- Diewert (1971), An application of the Shephard duality theorem: a generalized Leontief production function, Journal of Political Economy 79(3), 481-507: [doi:10.1086/259764](https://doi.org/10.1086/259764)
