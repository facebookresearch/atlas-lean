# Reducing a finite-quotient word problem to a finite family of matroids

From a finite presentation $\langle S\mid R\rangle$ and a word $w$ in the generators and their inverses, one can compute a finite family of matroids $M_1,\ldots,M_n$ with the following property. There is a homomorphism of the presented group to a finite group in which $w$ has nonidentity image if and only if at least one $M_i$ has a $c$-arrangement representation for some integer $c\ge 1$. The construction works for any fixed field. It is the family, not a representation or a value of $c$, that the algorithm outputs.

Theorem 9.1 states the finite-family result for arbitrary inputs. In its proof, Lemma 3.10 puts the relators in length-three form and makes the test word a generator. The geometric step uses a [generalized Dowling geometry](generalized-dowling-geometry.md): distinct candidate lines in Definition 4.3 must meet in at most one point. This incidence condition is not a conclusion of Lemma 3.10.

Given that triangle matroid, Theorem 4.6 detects the word by a weak representation in which the first-side word and identity subspaces differ. Theorem 7.6 constructs a polymatroid extension $g$ of the triangle matroid. The proof of Theorem 8.17 takes the matroid expansions of $2g$ that separate the two marked elements. A strict representation of one of these matroids recovers a weak representation distinguishing the pair; conversely, a weak witness gives a representable separating expansion. The two representations need not have the same scale.

## Depends on

- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Matroids](matroids-given-by-rank-functions.md)
- [Has CArrangement Representation](has-carrangement-representation.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Detecting a word in a finite quotient by weak representation rank](finite-quotient-detection-by-weak-rank.md)

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): Lemma 3.10 (relator length and test word); Definition 4.3, sentence after the displayed family of lines (intersection condition); §3.4, Proposition 3.11 and the paragraph following it (field convention); Theorems 4.6, 7.6 and 8.17 with its proof (separating expansions); Theorem 9.1 (computable finite family and direction of the equivalence). (not read; unverified)
