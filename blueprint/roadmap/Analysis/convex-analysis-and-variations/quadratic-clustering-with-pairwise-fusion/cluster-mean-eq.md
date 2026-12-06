# Cluster Mean eq

Let $x$ globally minimize `quadraticObjective` on $\mathbb R^I$ for finite $I$, real
observations $y_i$, $a_i>0$, $w_{ij}\ge0$ and $\lambda\ge0$. For $k\in I$, set
$C=\{i:x_i=x_k\}$ and let $d_i$ be $1$ on $C$ and $0$ elsewhere. The common fitted value is

$$x_k=\frac{\sum_{i\in C}a_i y_i
  -(\lambda/2)\sum_{i,j}w_{ij}\operatorname{sign}(x_i-x_j)(d_i-d_j)}{\sum_{i\in C}a_i}.$$

Only pairs crossing the cluster boundary contribute to the correction. The denominator is
positive because $k\in C$.
