# Determinant on classical K1

For a commutative ring $A$, define $\det:K_1(A)\to A^\times$ as the homomorphism induced by the finite matrix determinants. Thus the stable class of $g\in GL_n(A)$ maps to its unit determinant.

## Proof sketch

Finite determinants are unchanged by block stabilization $g\mapsto\operatorname{diag}(g,1)$, so they define a homomorphism on the stable general-linear group. Its target $A^\times$ is abelian, so it kills every commutator and their generated subgroup. Sending the class of $g$ to $\det(g)$ therefore defines a representative-independent homomorphism on classical $K_1(A)=GL(A)^{\mathrm{ab}}$.

## Depends on

- [The first algebraic K-group of a ring](../ring-k-one.md)
- [Unit-valued determinant of an invertible matrix](../../../../GroupTheory/linear-groups/general-linear-groups/matrix-group-foundations/unit-determinant-homomorphism.md)

## Proof depends on

- [Determinant of an upper block-triangular matrix](../../../../LinearAlgebra/determinants-and-matrix-identities/schur-complements/block-matrix-determinants/upper-block-triangular-determinant.md)
- [Abelianization of a group](../../../../GroupTheory/commutators-and-engel-conditions/abelianization.md)

## Sources

- H. Bass, J. Milnor and J.-P. Serre, Solution of the congruence subgroup problem for SL_n (n≥3) and Sp_2n (n≥2), Publications Mathématiques de l’IHÉS 33 (1967), 59–137 — [checked source](https://www.numdam.org/item/PMIHES_1967__33__59_0.pdf), §4, stable special K1 discussion, printed pp.97–98; the determinant construction is explicitly derived from finite determinants and the accepted classical abelianization model.
- C. A. Weibel, The K-book: An introduction to algebraic K-theory, Graduate Studies in Mathematics 145, AMS, 2013 — [checked source](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), III Definition 1.1 and Example 1.1.1, with Whitehead's Lemma 1.3.3.
