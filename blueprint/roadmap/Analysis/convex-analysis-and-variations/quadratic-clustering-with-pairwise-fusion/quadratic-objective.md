# Quadratic Objective

For real $a_i,y_i,x_i$ on a finite set $I$, pair weights $w_{ij}\ge0$ and $\lambda\ge0$,

$$F_\lambda(x)=\tfrac12\sum_{i\in I}a_i(x_i-y_i)^2
  +\tfrac\lambda2\sum_{i,j\in I}w_{ij}|x_i-x_j|.$$

The definition does not require $a_i>0$ or $w_{ij}=w_{ji}$. Positivity of the fidelity weights
is a hypothesis of the strict-convexity and uniqueness results.

## Sources

- T. D. Hocking, A. Joulin, F. Bach and J.-P. Vert, “Clusterpath: An Algorithm for Clustering using Convex Fusion Penalties”, §1.1, equations (2) and (4), and §2.1 (<https://icml.cc/2011/papers/419_icmlpaper.pdf>). The scalar formula here allows nonunit fidelity weights and averages the two orientations of each edge.
