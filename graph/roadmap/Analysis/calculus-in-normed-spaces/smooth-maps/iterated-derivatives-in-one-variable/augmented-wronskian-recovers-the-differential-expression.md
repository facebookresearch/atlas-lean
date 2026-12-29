# Recovering a differential expression from an augmented Wronskian

On an open interval $I$, take continuous real coefficients $q_0,\ldots,q_{n-1}$ and $n\ge1$ linearly independent real $C^n$ solutions $u_1,\ldots,u_n$ of $u^{(n)}+\sum_{j=0}^{n-1}q_j u^{(j)}=0$. Then for every $x\in C^n(I;\mathbb R)$ and $t\in I$,

$$
x^{(n)}(t)+\sum_{j=0}^{n-1}q_j(t)x^{(j)}(t)
=\frac{W(u_1,\ldots,u_n,x)(t)}{W(u_1,\ldots,u_n)(t)}.
$$

The numerator takes $x$ as its last function. With the leading coefficient fixed to one, the family of solutions therefore determines the coefficients uniquely.

## Depends on

- [Wronskian](wronskian.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Testing independence of solutions at one point](independence-of-solutions-from-one-wronskian.md)
- [Expansion of a determinant along a row](determinant-expansion-along-a-row.md)
- [A matrix with two equal rows has determinant zero](determinant-of-a-matrix-with-two-equal-rows.md)

## Expansion

- Prove that for each $j$ the vector $\bigl(u_j(t),u_j'(t),\ldots,u_j^{(n-1)}(t)\bigr)$ solves $y'(t)=A(t)\,y(t)$ on $I$, where $A(t)$ is the $n\times n$ matrix with entries $A_{i,i+1}(t)=1$ for $0\le i<n-1$, last row $\bigl(-q_0(t),\ldots,-q_{n-1}(t)\bigr)$ and all other entries $0$ (stated without proof in Teschl, 2012, §3.5, p. 87).
- Prove that if $U:I\to\mathbb R^{n\times n}$ is differentiable with $U(t)$ invertible and $U'(t)=B(t)\,U(t)$ for every $t\in I$, then $B(t)=U'(t)\,U(t)^{-1}$ for every $t\in I$ (stated without proof in Teschl, 2012, §3.4, p. 83).
- Prove that $\det(B^{\mathsf T})=\det B$ for every real $n\times n$ matrix $B$ (not covered in Teschl, 2012, §3.5, p. 88).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, p. 88, (3.109)–(3.111) and the expansion argument following (3.111); §3.4, p. 83, recovery of the system matrix from independent solution columns.
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the step locators follow its printed pages.
