# The toric ring of the centrally symmetric configuration of a unimodular integer matrix is Gorenstein

Let $K$ be a field and let $A$ be a $d\times n$ integer matrix of rank $d$, with columns $a_1,\ldots,a_n$. Assume that whenever a choice of $d$ columns has nonzero determinant, its absolute value is the same integer $\delta$. This is the meaning of *unimodular* here; it does not require $\delta=1$.

Form the **centrally symmetric configuration** $A^{\pm}$ by taking $(0,1)$ and the two columns $(a_i,1)$ and $(-a_i,1)$ for each $i$, all in $\mathbb Z^{d+1}$. For $v\in\mathbb Z^d$, write $t^v=\prod_{k=1}^d t_k^{v_k}$. The toric ring of this configuration is the following subalgebra of a Laurent polynomial ring with one extra variable $s$:

$$K[A^{\pm}]=K[s,\;s t^{a_i},\;s t^{-a_i}\mid 1\le i\le n]\ \subseteq\ K[t_1^{\pm1},\ldots,t_d^{\pm1},s].$$

The exponent of $s$ grades this algebra, and all the indicated generators have degree one. **Ohsugi–Hibi’s Theorem 2.15 states that $K[A^{\pm}]$ is Gorenstein.**

## Depends on

- The coefficients belong to a [Field](../../rings-and-fields/field.md). The exponents of the $t_k$ may be negative, so both signs of a column give monomials in the ambient ring.
- [Determinant of a linear map](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det.md) gives the determinant of the endomorphism of $\mathbb Z^d$ represented in its standard basis by the chosen $d$ columns.
- [Gorenstein local ring](../../../RingTheory/local-rings/depth-and-regular-sequences/gorenstein-local-ring.md) gives the meaning for a Noetherian ring that need not be local: at each prime, the localized ring has finite injective dimension over itself.

## Proof depends on


- Corollary 1.5 allows the columns to be expressed in a basis of the lattice they generate, preserving the toric ring up to isomorphism while making the common absolute value of the nonzero maximal minors one.
- For the normalized matrix, Lemma 2.11 identifies the [Lattice polytope spanned by integer points](../../../Combinatorics/polytopes-simplicial-complexes/unimodality-of-h-vectors/lattice-polytope.md) of $A^{\pm}$ as Gorenstein Fano: after projecting the height-one slice to the column coordinates, its only interior lattice point is the origin and its polar has integral vertices.
- By the criterion of De Negri and Hibi (Corollary (1.2), as recalled in the proof), the Ehrhart ring of this polytope is Gorenstein; its degree-$j$ monomials are indexed by the lattice points in the $j$-fold dilate.
- Corollary 2.8 gives normality of the toric ring, and Lemma 2.14 in the normalized lattice identifies it with the Ehrhart ring by expressing every lattice point of each positive integral dilate as a sum of that many generating points.
- [A basis of the column lattice normalizes the maximal minors](unimodular-column-lattice-normalization.md)
- [The height-one configuration generates the column lattice times the height lattice](height-one-configuration-lattice.md)
- [Normality gives a fixed-length decomposition in each dilate](normal-configuration-dilate-decomposition.md)
- [The normal toric ring is the Ehrhart ring in column-lattice coordinates](normalized-toric-ehrhart-identification.md)

## Related results

- [The component supported on one degree fiber](https://github.com/facebookresearch/atlas-lean/blob/5bc947b5211863f265b7b36d80889d52f3c2c83e/graph/roadmap/Algebra/graded-structures/monoid-algebras-as-graded-direct-sums/component-from-a-degree-fiber.md) describes how a degree label groups monomials. Here the label is the last exponent of the configuration monomial.

## Sources

- Hidefumi Ohsugi and Takayuki Hibi, *Centrally symmetric configurations of integer matrices*, Nagoya Mathematical Journal **216** (2014), 153–170. DOI: `10.1215/00277630-2857555`; Zbl 1353.13034. Locators in [arXiv:1105.4322v1](https://arxiv.org/abs/1105.4322v1): construction on p. 1; unimodularity and Corollary 1.5 on p. 3; Corollary 2.8 on p. 5; Lemmas 2.11 and 2.14 on pp. 6–7; Theorem 2.15 and its proof on p. 7.
