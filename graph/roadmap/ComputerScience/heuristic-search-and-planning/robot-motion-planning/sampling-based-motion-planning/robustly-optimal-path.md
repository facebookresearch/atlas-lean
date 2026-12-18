# Robustly optimal solution of a path-planning problem

Fix an open-goal planning instance $(F,x_0,G)$. A cost function $c$ assigns a nonnegative real number to every path. It is admissible if it satisfies three conditions: a collision-free path has zero cost exactly when it is constant; for all paths $\sigma_1,\sigma_2$ with $\sigma_1(1)=\sigma_2(0)$, one has $c(\sigma_1)\le c(\sigma_1\mid\sigma_2)$; and there exists a constant $K>0$ such that $c(\sigma)\le K\operatorname{TV}(\sigma)$ for every path $\sigma$. Here $\sigma_1\mid\sigma_2$ traverses the two paths in order, each rescaled linearly to occupy half of $[0,1]$. Euclidean path length is an admissible cost. For an admissible $c$, a feasible path $\sigma^*$ is robustly optimal if it minimizes $c$ among feasible paths, has weak $\delta$-clearance for some $\delta>0$, and satisfies $c(\sigma_j)\to c(\sigma^*)$ for every sequence of collision-free paths with $\|\sigma_j-\sigma^*\|_{\mathrm{BV}}\to 0$. The approximating paths need not be feasible for the planning instance.

## Depends on

- [Feasible path to an open goal region](feasible-path-to-open-goal.md)
- [Weak clearance of a collision-free path](weak-delta-clearance.md)

## Proof depends on

None.

## Sources

- S. Karaman and E. Frazzoli, "Sampling-based Algorithms for Optimal Motion Planning", The International Journal of Robotics Research (2011), author manuscript at https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf, Section 2.1, cost assumptions and Problem 3, manuscript pp. 6–7; Section 4.2, definition of a robustly optimal solution preceding Definition 24, manuscript p. 22.
