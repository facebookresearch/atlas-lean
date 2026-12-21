# Finite group images give weak representations of Dowling geometries

Let $\langle S\mid R\rangle$ be a finite presentation with length-three relators for which distinct candidate lines in Definition 4.3 meet in at most one point. Write $G_{S,R}$ for its group, and let $\phi:G_{S,R}\to H$ be a homomorphism to a finite group. Put $n=|H|$ and fix any field $F$. For a label $a$ let $P_a$ be the permutation matrix on the basis $H$ of $F^H$ given by left multiplication by $\phi(a)$; in particular $P_e=I_n$.

The following subspaces of $(F^n)^3$ weakly represent the generalized Dowling geometry $N_{S,R}$ with respect to its triangle basis. Assign vertex $b^{(i)}$ the $i$th coordinate space. Assign the copy $a^{(i)}$ of a label the column span of the block column with $-I_n$ in row $i$, $P_a$ in row $i+1$ and zero in row $i+2$, cyclically modulo three. The scale of this weak representation is $n$.

For instance, for a relator $xyz$ the subspaces for $x^{(2)},y^{(1)},z^{(3)}$ span a space of dimension $2n$: the matrix product in the block-rank formula is $P_xP_yP_z=I_n$.

## Depends on

- [Generalized Dowling geometry of a group presentation](generalized-dowling-geometry.md)
- [Weak representations relative to a matroid basis](weak-representation-relative-to-a-basis.md)

## Proof depends on

- [Block rank in the multiplicative von Staudt construction](multiplicative-von-staudt-block-rank.md)

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): Definition 4.3 (line-intersection condition); Proposition 4.4, its displayed block matrix and the relator calculation in its proof, using Lemma 3.6(b). (not read; unverified)
