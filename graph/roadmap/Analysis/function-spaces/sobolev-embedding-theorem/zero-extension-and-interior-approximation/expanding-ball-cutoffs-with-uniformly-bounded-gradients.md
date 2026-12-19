# Expanding-ball cutoffs with uniformly bounded gradients

**Lemma (Kinnunen, proof of Lemma 1.28).** Let $n\ge 1$ be an integer and write $B(0,r)$ for the open Euclidean ball of radius $r$ centered at the origin in $\mathbb R^n$. There exist a constant $C<\infty$ and, for every integer $k\ge 1$, a function $\eta_k\in C_c^\infty(\mathbb R^n)$ such that

$$
\operatorname{supp}\eta_k\subset B(0,k+1),\qquad
\eta_k=1\text{ on }B(0,k),\qquad
0\le\eta_k\le 1,\qquad
|\nabla\eta_k|\le C.
$$

Here $C_c^\infty$ denotes the smooth functions with compact support, and the last two bounds hold throughout $\mathbb R^n$, with the same $C$ for all $k$.

## Depends on

- [Euclidean space $\mathbb{R}^n$](../e.md)
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026, [§1.9, opening of the proof of Lemma 1.28, p. 24](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=27).
