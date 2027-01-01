# Repetition and rational affine rays obstruct toral mixing

Let $(M_n)_{n\ge1}$ be a sequence of $2\times2$ integer matrices of determinant one and put $h_n=\max_{1\le i,j\le2}|(M_n)_{ij}|$. The sequence fails to mix on the two-torus if and only if at least one of the following holds:

1. There is a fixed matrix $R$ such that $M_n=R$ for infinitely many $n$.
2. There are fixed $2\times2$ rational matrices $A,B$ and strictly increasing positive indices $(n_k)_{k\ge1}$ such that $h_{n_k}\to\infty$ and $M_{n_k}=A+h_{n_k}B$ for every $k\ge1$.

In case 2, $M_{n_k}/h_{n_k}\to B$, $\max_{1\le i,j\le2}|B_{ij}|=1$, and $\det B=0$. In case 1, the same affine formula holds on the constant subsequence with $A=0$ and $B=R/\max_{1\le i,j\le2}|R_{ij}|$; this normalized matrix is invertible.

## Depends on

- [Mixing along a sequence on the two-torus](mixing-for-toral-sequences.md)

## Proof depends on

- [Finite Fourier collisions characterize toral sequence mixing](finite-fourier-collisions.md)
- [Integral shear form for a fixed frequency collision](fixed-frequency-shear-form.md)

## Sources

- Frédéric Paulin, *Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*, Université Paris-Saclay M2 lecture notes, 2026–27 preliminary version, [PDF](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), §14.1, Exercise E.110 C(3), p. 408; §14.2, solution of C(3), pp. 413–414.
