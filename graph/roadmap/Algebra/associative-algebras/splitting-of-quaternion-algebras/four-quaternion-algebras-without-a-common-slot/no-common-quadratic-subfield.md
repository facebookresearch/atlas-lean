# No common quadratic subfield for four quaternion algebras over the complex rational function field in two variables

Let $x,y$ be algebraically independent over $\mathbb C$ and put $F=\mathbb C(x,y)$. For $a,b\in F^\times$, the symbol $(a,b)_F$ denotes the quaternion algebra with $F$-basis $1,i,j,ij$ and relations $i^2=a$, $j^2=b$, $ij=-ji$.

**Chapman–Tignol, Theorem A.** For the four $F$-algebras

$$
(x,y)_F,\qquad (x,y+1)_F,\qquad (y,x+1)_F,\qquad (y,xy+1)_F,
$$

there is no quadratic field extension $E/F$ admitting an $F$-algebra embedding into each of them. This is the assertion that they have no common maximal subfield: the four embeddings would have the same source $E$, but their images need not be identified as subsets of a larger algebra.

## Depends on

- [The function field $\mathbb{C}(x_1, \dots, x_n)$](../../../../FieldTheory/galois-theory/essential-dimension-of-symmetric-groups/roots-field.md) gives the base field at $n=2$: the parameters are rational functions in two indeterminates, not particular complex numbers.
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md) gives the meaning of *quadratic* here: $\dim_F E=2$, and every embedding must fix the given copy of $F$.

## Proof depends on

- The dictionary on p. 1 identifies the reduced norm of $(a,b)_F$, written in coordinates in [Quaternion algebras with isotropic norm form split](../nonempty-alg-equiv-matrix-of-norm-form-e.md), with the Pfister form $\langle1,-a\rangle\otimes\langle1,-b\rangle$, so a common quadratic subfield would give a common one-fold Pfister factor of the four norms.
- Proposition 2, recalled from Adam Chapman’s Theorem 3.3, excludes a common one-fold factor for the characteristic-two residue forms because $1,\bar x,\bar y,\bar x\bar y$ are linearly independent over the squares of the residue field.
- Proposition 3 rescales the pure-subform equations and reduces them in the valuation ring of the Gauss extension of a dyadic valuation (see [Residue field of a local ring](../../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)); anisotropy of the residue forms forces their common value to be nonzero and hence gives the forbidden factor, while the identification on p. 3 matches the four original forms to the four quaternion norms.
- [The four quaternion norms as indexed Pfister forms](four-quaternion-norm-forms.md)
- [No common one-fold factor for the four residue Pfister forms](no-common-residue-pfister-factor.md)
- [A common Pfister factor forces a nonzero common residue value](common-nonzero-residue-value.md)

## Expansion


The indexed norm forms record the four ordered parameter pairs. The reduction shows that a common one-fold factor would force a nonzero common value in the pure residue forms, and the characteristic-two obstruction rules out a common one-fold factor in the full residue forms. Two steps remain: passing from embeddings of a single quadratic field to a common factor of the original norms, and passing from the nonzero common pure residue value to a common factor of the residue forms.

## Related results

- [A constant Artin–Schreier splitting field determines an anisotropic two-fold Pfister form](https://github.com/facebookresearch/atlas-lean/blob/14fbda68868849ac7588cc7eb3509d4cfd30b04e/graph/roadmap/Algebra/associative-algebras/splitting-of-quaternion-algebras/constant-quadratic-splitting-over-laurent-series/constant-artin-schreier-splitting-field.md) concerns two forms over a Laurent series field of characteristic two with a specified constant splitting extension; here the ground field has characteristic zero and the question is whether a single quadratic extension works for four algebras.

## Sources

- Adam Chapman and Jean-Pierre Tignol, *Linkage of Pfister forms over $\mathbb C(x_1,\ldots,x_n)$*, Annals of K-Theory **4** (2019), no. 3, 521–524, DOI `10.2140/akt.2019.4.521` (Zbl 1462.11031). Locators in [arXiv:1903.02776v1](https://arxiv.org/abs/1903.02776v1): Theorem A and the norm-form interpretation on p. 1; Notation 1 and Propositions 2–3 on p. 2; conclusion of the reduction argument and deduction of Theorem A on p. 3.
