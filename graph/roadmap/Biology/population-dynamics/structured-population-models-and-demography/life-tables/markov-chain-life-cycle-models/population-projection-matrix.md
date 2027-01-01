# Projection matrix from transition and fertility

Consider a discrete-time population with a positive integer number $m$ of classes. The transition matrix $T=(T_{ij})\in\mathbb{R}^{m\times m}$ records survival and movement: for $1\le i,j\le m$, $T_{ij}\ge 0$ is the fraction of class-$j$ individuals that survive one step and enter class $i$, with $\sum_{i=1}^m T_{ij}\le 1$ for each $j$. The fertility matrix $F=(F_{ij})\in\mathbb{R}^{m\times m}$ has entries $F_{ij}\ge 0$ giving the number of class-$i$ newborns produced in one step per class-$j$ individual. The projection matrix is $P=T+F$. If $x_k\in\mathbb{R}_{\ge 0}^{m}$ is the column vector of class abundances at time $k$, the model evolves by $x_{k+1}=Px_k$ for every integer $k\ge 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- C.-K. Li and H. Schneider, "Applications of Perron–Frobenius theory to population dynamics", Journal of Mathematical Biology 44 (2002), 450–462, doi:10.1007/s002850100132, arXiv:math/0109008v1, Section 1, equations (1)–(3).
