# Singular support of a distribution

For a distribution $u \in \mathcal{D}'(U)$ on an open set $U \subseteq \mathbb{R}^n$ ($n \ge 1$), the singular support $\operatorname{sing\,supp}(u)$ is the complement in $U$ of the largest open subset on which $u$ coincides with a $C^\infty$ function.

Equivalently, a point $x_0 \in U$ does not belong to $\operatorname{sing\,supp}(u)$ if and only if there exist an open neighborhood $V \subseteq U$ of $x_0$ and a function $f \in C^\infty(V; \mathbb{C})$ such that

$$
\langle u, \varphi \rangle = \int_V f(x) \varphi(x)\,dx \qquad \text{for all } \varphi \in C_c^\infty(V).
$$

Because smoothness is a local property and distributions glue along open covers via smooth partitions of unity, the union of all open sets on which $u$ is smooth is itself an open set on which $u$ is smooth; hence $\operatorname{sing\,supp}(u)$ is a closed subset of $U$ satisfying $\operatorname{sing\,supp}(u) \subseteq \operatorname{supp}(u)$. Moreover, $\operatorname{sing\,supp}(u) = \emptyset$ if and only if $u \in C^\infty(U)$, and $\operatorname{sing\,supp}(Pu) \subseteq \operatorname{sing\,supp}(u)$ for every linear differential operator $P$ with $C^\infty(U)$ coefficients.

## Depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)

## Proof depends on

- [Convergence of test functions](../spaces-of-test-functions/convergence-of-test-functions.md)
- [Smooth partitions of unity subordinate to a finite open cover](../test-function-partition-of-unity.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Definition 2.2.3, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
