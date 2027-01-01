# Realizing polynomial systems by von Staudt matroids

From a finite system $P$ of polynomial equations with integer coefficients in noncommuting variables, one can compute a finite family of rank-three matroids such that, for **each** division ring $D$, the system has a solution in $D$ if and only if at least one matroid in the family is representable over $D$. The family is computed from the equations, not from the ring.

Auxiliary variables first reduce the equations to additions and ordered multiplications, with distinguished variables for $0$ and $1$. The von Staudt construction prescribes dependencies of points in the right projective plane to express these operations. It need not prescribe the entire matroid: different solutions may give additional dependencies. One therefore enumerates matroids on the finite labeled ground set in which each prescribed dependent set is dependent, subject to the frame, loop and nonparallelism conditions of Definition 3.4. A solution gives a representation of one of these matroids. Conversely, normalizing the frame of a representation recovers coordinates that solve the equations in the same ring.

## Depends on

- [Matroids given by rank functions](../matroids-given-by-rank-functions.md)
- [Representations of matroids over division rings](../representations-of-matroids-over-division-rings.md)

## Proof depends on

- [Projective space of a vector space over a division ring](../../../../Geometry/affine-and-projective-geometry/projective-spaces-and-incidence/projective-space-of-a-vector-space.md)

## Expansion

Separate the reduction to atomic equations (Lemma 3.2) from the projective coordinate normalization (Lemma 2.4) and the incidence configurations for addition and ordered multiplication (§3.2).

## Sources

- L. Kühne, R. Pendavingh and G. Yashfe, [“Von Staudt constructions for skew-linear and multilinear matroids”](https://doi.org/10.5070/C63160429), *Combinatorial Theory* 3 (2023), no. 1, article 16; Lemma 2.4, Lemma 3.2, Definition 3.4 and Theorem 3.5(i)–(ii), pp. 5–11 of [arXiv:2012.07361v1](https://arxiv.org/abs/2012.07361v1).
