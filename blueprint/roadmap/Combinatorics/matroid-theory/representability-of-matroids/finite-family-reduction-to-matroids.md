# Reducing a finite-quotient word problem to a finite family of matroids

From a finite presentation $\langle S\mid R\rangle$ and a word $w$ in the generators and their inverses, one can compute a finite family of matroids $M_1,\ldots,M_n$ with the following property. There is a homomorphism of the presented group to a finite group in which $w$ has nonidentity image if and only if at least one $M_i$ has a $c$-arrangement representation for some integer $c\ge 1$. The construction works for any fixed field. It is the family, not a representation or a value of $c$, that the algorithm outputs.

First rewrite the instance so that the relators have length three and the test word is a generator (Lemma 3.10). In the corresponding triangle matroid, a finite image detects the word exactly when a weak representation distinguishes its first-side subspace from the identity subspace (Theorem 4.6). Theorem 8.17 passes from that weak representation to strict representations of a finite family: the proof takes the matroid expansions of the doubled polymatroid $2g$ that separate the two marked elements, where $g$ is the extension constructed in Theorem 7.6. A representation of one of these matroids recovers a weak representation distinguishing the pair; conversely a weak witness gives a representable separating expansion. Neither direction requires the weak and strict representations to have the same scale.

## Depends on

- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Matroids](matroids-given-by-rank-functions.md)
- [Has CArrangement Representation](has-carrangement-representation.md)
- [Field](../../../Algebra/rings-and-fields/field.md)

## Proof depends on

- [Detecting a word in a finite quotient by weak representation rank](finite-quotient-detection-by-weak-rank.md)

## Sources

- L. Kühne and G. Yashfe, “Representability of matroids by $c$-arrangements is undecidable”, *Israel Journal of Mathematics* 252 (2022), 95–147, [doi:10.1007/s11856-022-2345-z](https://doi.org/10.1007/s11856-022-2345-z). In [arXiv:1912.06123v2](https://arxiv.org/abs/1912.06123v2): Lemma 3.10 (input normalization); §3.4, Proposition 3.11 and the paragraph following it (field convention); Theorems 4.6, 7.6 and 8.17 with its proof (separating expansions); Theorem 9.1 (computable finite family and direction of the equivalence).
