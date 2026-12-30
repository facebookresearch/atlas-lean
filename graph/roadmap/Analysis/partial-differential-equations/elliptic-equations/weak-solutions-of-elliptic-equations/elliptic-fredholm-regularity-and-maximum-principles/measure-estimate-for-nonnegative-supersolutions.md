# Superlevel sets of nonnegative supersolutions in nondivergence form decay like a power

Write $B_\rho$ for the open ball of radius $\rho$ about the origin of $\mathbb R^n$. Let $\theta>0$ and $\Lambda\ge\theta$. There are constants $\delta\in(0,1)$, $\varepsilon>0$ and $C$ that depend only on $n$, $\theta$ and $\Lambda$ with the following property.

Let $(a^{ij})$ be a symmetric matrix of measurable functions on $B_8$ with $\sum_{i,j}a^{ij}\xi_i\xi_j\ge\theta|\xi|^2$ for all $\xi\in\mathbb R^n$ and $|a^{ij}|\le\Lambda$. Let $u\ge0$ be a continuous function on $\overline{B_8}$ that belongs to $W^{2,n}(B_8)$ and satisfies

$$
\sum_{i,j}a^{ij}u_{x_ix_j}\le\delta\,(1+u+|Du|)\qquad\text{almost everywhere in }B_8 .
$$

This is what $Lu\ge0$ implies for a [nondivergence-form operator](nondivergence-uniformly-elliptic-operator.md) $L$ with the leading coefficients $a^{ij}$ and small lower-order coefficients. If $u(x_*)\le1$ for some $x_*\in\overline{B_1}$, then

$$
\bigl|\{x\in B_1:u(x)>t\}\bigr|\le C\,t^{-\varepsilon}\qquad(t>0).
$$

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md)

## Proof depends on

- [Local smooth approximation of Sobolev functions by mollification](../../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [Area formula for locally Lipschitz maps](../../../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/area-formula-for-locally-lipschitz-maps.md)
- [Fivefold covering by disjoint open balls](../../../../../MeasureTheory/differentiation-of-measures/fivefold-covering-by-disjoint-open-balls.md)

## Expansion

First compare the statement with the weak Harnack inequality in the book of Gilbarg and Trudinger, Theorem 9.22. The proof slides paraboloids from below until they touch the graph of $u$ and compares the set of contact points with the set of vertices.

## Sources

- D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001, <https://doi.org/10.1007/978-3-642-61798-0>, Section 9.8, Theorem 9.22 (not read; unverified), for the weak Harnack inequality, which implies an estimate of this kind.
- The form given here and its proof are derived here.
