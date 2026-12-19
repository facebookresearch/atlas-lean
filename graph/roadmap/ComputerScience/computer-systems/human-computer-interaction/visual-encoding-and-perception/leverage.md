# Leverage

Diagonal leverage scores of the simple linear regression with an intercept fitted to quartet
sample $k$ ($k = 0, 1, 2, 3$ for sets I–IV): for its eleven predictor values
$x_{k,0}, \ldots, x_{k,10}$, with mean $\bar x = (x_{k,0} + \cdots + x_{k,10})/11$
(`Causality.popMean`) and unnormalized centered sum of squares
$S_{xx} = \sum_j (x_{k,j} - \bar x)^2$, the leverage of observation $i$ is
$h_i = 1/11 + (x_{k,i} - \bar x)^2/S_{xx}$. For set IV ($k = 3$), ten points have $x = 8$ and one
has $x = 19$, so $\bar x = 9$ and $S_{xx} = 110$; the ten points have leverage $1/11 + 1/110 = 1/10$
and the point at $x = 19$ has leverage $1/11 + 100/110 = 1$.
