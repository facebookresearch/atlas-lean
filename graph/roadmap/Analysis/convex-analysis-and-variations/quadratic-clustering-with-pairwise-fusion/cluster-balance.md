# Cluster Balance

Let $I$ be finite, $a_i,y_i\in\mathbb R$, $w_{ij}\ge0$ and $\lambda\ge0$. Suppose $x$
globally minimizes `quadraticObjective` and $d\in\mathbb R^I$ satisfies $d_i=d_j$ whenever
$x_i=x_j$. Moving the fitted values in direction $d$ gives the balance equation

$$\sum_i a_i(x_i-y_i)d_i
  +\tfrac\lambda2\sum_{i,j}w_{ij}\operatorname{sign}(x_i-x_j)(d_i-d_j)=0.$$

Positivity of the $a_i$ is not assumed: the hypothesis is that a minimizer is given.
