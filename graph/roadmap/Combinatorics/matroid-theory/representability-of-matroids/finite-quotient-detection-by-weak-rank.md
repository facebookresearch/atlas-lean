# Detecting a word in a finite quotient by weak representation rank

Let $\langle S\mid R\rangle$ be a finite presentation with length-three relators for which distinct candidate lines in Definition 4.3 meet in at most one point. Let $B$ be the triangle basis of the resulting matroid $N_{S,R}$, and write $G_{S,R}$ for the presented group. Fix $w\in S$ and a field $F$. The following are equivalent:

1. There is a finite group $H$ and a homomorphism $\phi:G_{S,R}\to H$ with $\phi(w)\ne 1$.
2. For some integer $c\ge 1$ there is a weak $c$-representation $A$ of $N_{S,R}$ over $F$ relative to $B$ such that $r_A^c(\{w^{(1)},e^{(1)}\})>1$, where $e$ is the identity label.

The strict inequality says that the two $c$-dimensional subspaces are **distinct**, not that they meet only at zero. In normalized coordinates, if $T_w$ is the matrix for $w$, then

$$
r_A^c(\{w^{(1)},e^{(1)}\})=1+\frac{\operatorname{rank}(T_w-I_c)}{c}.
$$

Thus $T_w$ need only move some vector; it may have nonzero fixed vectors. In the forward direction the regular representation of $H$ supplies a witness over any field. In the reverse direction $T_w\ne I_c$ in the finitely generated matrix image, and Malcev's residual finiteness theorem separates it from the identity in a finite quotient.

## Depends on

- [Generalized Dowling geometry of a group presentation](generalized-dowling-geometry.md)
- [Weak representations relative to a matroid basis](weak-representation-relative-to-a-basis.md)

## Proof depends on

- [Finite group images give weak representations of Dowling geometries](finite-images-give-weak-representations.md)
- [Recovering a matrix group from a weak Dowling representation](matrix-group-from-a-weak-representation.md)
- [Malcev's theorem on linear groups](../../../GroupTheory/linear-groups/malcev-residually-finite.md)

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): Definition 4.3 (line-intersection condition); Theorem 4.6, equation (2) and both directions of its proof; Lemma 3.6(a) for the rank of the pair; §2, the discussion of intersecting subspaces after Figure 1. (not read; unverified)
