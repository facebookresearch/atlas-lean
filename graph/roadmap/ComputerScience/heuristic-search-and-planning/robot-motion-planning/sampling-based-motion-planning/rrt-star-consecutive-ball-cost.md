# RRT* cost comparison across consecutive balls

Consider point-goal RRT\* in dimension $d\ge 2$ with fixed steering limit $\eta>0$. Let $c^*$ be the robust optimum from $s$ to $t$ in the free set $F$, and $\zeta_d$ the volume of the Euclidean unit ball. Fix $0<\varepsilon<1$, $0<\theta<1/4$ and $0<\mu<1$. Use the repaired radius

$$
r(m)=\gamma\left(\frac{\log m}{m}\right)^{1/(d+1)},\qquad
\gamma\ge (2+\theta)\left(\frac{(1+\varepsilon/4)c^*|F|}{(d+1)\theta(1-\mu)\zeta_d}\right)^{1/(d+1)},
$$

where $|F|$ is Lebesgue measure. Take a continuous path $\sigma$ from $s$ to $t$ of length at most $(1+\varepsilon/4)c^*$ whose Euclidean $\delta$-neighbourhood lies in $F$ for some $\delta>0$.

For sufficiently large iteration budgets $n$, the following local comparison holds. Put $a_n=r(n)/(2+\theta)$. Take two successive balls $B_{a_n}(x_i)$ and $B_{a_n}(x_{i+1})$ of positive radius along $\sigma$, with centres on the path satisfying

$$
\lVert x_i-x_{i+1}\rVert\le \theta a_n.
$$

Here $B_a(x)$ is the closed Euclidean ball of radius $a$ about $x$. Suppose the tree inserts a vertex $X_j$ in the first ball at iteration $j$ and a vertex $X_k$ in the second ball at iteration $k$, where $1\le j<k\le n$.

Writing $C_k(v)$ for the length of the tree path from $s$ to $v$ **at the end of iteration $k$**, one has

$$
C_k(X_k)\le C_k(X_j)+\lVert X_j-X_k\rVert.
$$

## Depends on

- [Point-goal RRT* with the repaired radius](rrt-star-repaired-radius-tree.md)
- [Path Problem](../configuration-spaces-for-motion-planning/path-problem.md)
- [Solution of a path problem](../configuration-spaces-for-motion-planning/is-solution.md)
- [Is Robust Path](../../../not-yet-classified/robust-feasibility/is-robust-path.md)
- [Path Length](../../../not-yet-classified/robust-feasibility/path-length.md)
- [Robust Optimum](../../../not-yet-classified/robust-feasibility/robust-optimum.md)
- [Poly Length](../../../not-yet-classified/optimality/poly-length.md)

## Proof depends on

None.

## Sources

- K. Solovey, L. Janson, E. Schmerling, E. Frazzoli and M. Pavone, *Revisiting the Asymptotic Optimality of RRT\**, ICRA 2020, [accepted manuscript](https://par.nsf.gov/servlets/purl/10192531), §II, Definitions 1–3 and Algorithm 2 (robust optimum and tree costs); §IV, Theorem 1, equations (2)–(3), the path, balls and time windows preceding Claim 1, and Claim 1 with its proof (comparison for one adjacent pair).
