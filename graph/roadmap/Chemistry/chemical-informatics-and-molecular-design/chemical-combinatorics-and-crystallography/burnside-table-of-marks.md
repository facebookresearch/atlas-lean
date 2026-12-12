# Burnside Table of Marks Theorem for Orbit Types

A finite set acted on by a finite group is determined up to isomorphism by its numbers of fixed points under subgroups, and the square, triangular table of marks can be inverted to count the orbits of each stabilizer type.

Let $G$ be a finite group and let $H_1,\dots,H_r$ represent the conjugacy classes of subgroups of $G$, ordered so that $|H_1|\leq|H_2|\leq\cdots\leq|H_r|$. For a finite $G$-set $X$ and a subgroup $K\leq G$, the mark of $K$ on $X$ is $\varphi_K(X)=|X^K|$, the number of points fixed by every element of $K$; it depends only on the conjugacy class of $K$. The table of marks is the $r\times r$ matrix $M$ with entries $M_{ij}=\varphi_{H_i}(G/H_j)$, the number of cosets $gH_j$ with $H_i\leq gH_jg^{-1}$.

**Theorem.**

1. Two finite $G$-sets $X,Y$ are isomorphic if and only if $\varphi_{H_i}(X)=\varphi_{H_i}(Y)$ for all $i=1,\dots,r$.
2. $M_{ij}=0$ unless $H_i$ is conjugate to a subgroup of $H_j$; in particular $M$ is upper triangular for the chosen order, and $M_{ii}=[N_G(H_i):H_i]\neq0$, so $M$ is invertible over $\mathbb{Q}$.
3. If $a_j(X)$ denotes the number of $G$-orbits of $X$ whose stabilizers are conjugate to $H_j$, then $\varphi_{H_i}(X)=\sum_{j}M_{ij}a_j(X)$ for every $i$, hence the vector $(a_j(X))_j$ equals $M^{-1}(\varphi_{H_i}(X))_i$.

## Context

When $X$ is a set of substituted skeletons acted on by a molecular symmetry group, the orbits are isomers and their stabilizers are the isomer point groups, so inverting the table of marks counts isomers of each symmetry type, the approach systematized by Fujita in chemical enumeration.

## Depends on

None.

## Proof depends on

None.

## Expansion

Every finite $G$-set is a disjoint union of transitive ones, each isomorphic to $G/H_j$ for the stabilizer class $H_j$ of the orbit, and marks are additive over disjoint unions, which gives the linear relation in part 3. A coset $gH_j$ is fixed by $H_i$ exactly when $g^{-1}H_ig\leq H_j$, which yields the vanishing criterion; if $H_i$ is subconjugate to $H_j$ and $|H_i|=|H_j|$ they are conjugate, so with the order by cardinality the matrix is triangular, and the diagonal entry counts cosets $gH_i$ with $g\in N_G(H_i)$. Invertibility of $M$ then shows the multiplicities $a_j(X)$, and hence the isomorphism type of $X$, are determined by the marks, proving part 1. Prerequisites are the orbit decomposition of finite $G$-sets, the orbit-stabilizer bijection $G/H\cong$ orbit, and triangular matrix inversion over $\mathbb{Q}$.

## Sources

- [A. Kerber, Applied Finite Group Actions, 2nd ed., Algorithms and Combinatorics 19, Springer (1999), Ch. on the table of marks](https://doi.org/10.1007/978-3-662-11167-3)
- [S. Fujita, Symmetry and Combinatorial Enumeration in Chemistry, Springer (1991), Ch. 3](https://doi.org/10.1007/978-3-642-76696-1)
