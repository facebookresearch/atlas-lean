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

- Prove that if two equations $x^{(n)}+\sum_{j=0}^{n-1}p_jx^{(j)}=0$ and $x^{(n)}+\sum_{j=0}^{n-1}\tilde p_jx^{(j)}=0$ with real coefficient functions on $I$ have the same $n$ linearly independent solutions $u_1,\ldots,u_n\in C^n(I;\mathbb R)$, then $\tilde p_j=p_j$ on $I$ for every $j$ (Teschl, 2012, §3.5, p. 88).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=99), AMS Graduate Studies in Mathematics 140, §3.5, p. 88, (3.109)–(3.111) and the expansion argument following (3.111); §3.4, p. 83, recovery of the system matrix from independent solution columns.
