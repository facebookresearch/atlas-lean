# Abel’s identity for solutions of a scalar linear equation

Let $n\ge1$ and let $q_0,\ldots,q_{n-1}$ be continuous real functions on an open interval $I$. Suppose $u_1,\ldots,u_n\in C^n(I;\mathbb R)$ solve

$$
u^{(n)}+\sum_{j=0}^{n-1}q_j u^{(j)}=0,\qquad u^{(0)}=u.
$$

Write $W(t)=W(u_1,\ldots,u_n)(t)$ for their Wronskian. For any $s,t\in I$,

$$
W(t)=W(s)\exp\!\left(-\int_s^t q_{n-1}(v)\,dv\right).
$$

The solutions need not be independent.

## Depends on

- [Wronskian](wronskian.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../continuous-differentiability-on-a-set.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Liouville's formula for the Wronski determinant of a linear system](liouville-formula-for-the-wronski-determinant.md)

## Expansion

- Prove that for each $j$ the vector $\bigl(u_j(t), u_j'(t), \ldots, u_j^{(n-1)}(t)\bigr)$ solves $x'(t) = A(t)\,x(t)$ on $I$, where $A(t)$ is the $n \times n$ matrix with entries $A_{i,i+1}(t) = 1$ for $0 \le i < n-1$, last row $\bigl(-q_0(t), \ldots, -q_{n-1}(t)\bigr)$ and all other entries $0$ (stated without proof in Teschl, 2012, §3.5, p. 87).
- Prove that $\operatorname{tr}A(t)=-q_{n-1}(t)$ for every $t\in I$, for the matrix $A(t)$ of the previous step (used without proof in Teschl, 2012, §3.5, p. 88, (3.110)).
- Prove that $\det(B^{\mathsf T}) = \det B$ for every real $n \times n$ matrix $B$ (not covered in Teschl, 2012, §3.5, p. 88).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, pp. 87–88, (3.102), (3.104)–(3.105) and (3.109)–(3.110); §3.4, p. 83, Lemma 3.11, (3.90)–(3.91).
- Author's preliminary version of Teschl (2012), `ode.pdf`, SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e, read; the step locators follow its printed pages.

## Related topics

- [Liouville's formula for the principal matrix solution](../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md)
