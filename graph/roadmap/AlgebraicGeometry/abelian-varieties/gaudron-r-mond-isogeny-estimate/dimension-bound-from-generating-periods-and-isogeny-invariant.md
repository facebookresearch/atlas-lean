# Dimension bound from generating periods and the isogeny invariant

Let $H$ be a complex [abelian variety](../abelian-schemes/abelian-scheme.md) with [period lattice](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md) $\Omega_H \subset t_H$. Write $H$, up to an isogeny, meaning a surjective homomorphism with finite kernel, as $\prod_{i=1}^t H_i^{r_i}$ with each $H_i$ simple, having no nonzero proper abelian subvariety, and pairwise non-isogenous by [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md), and define

$$\nu(H) = \sum_{i=1}^t \frac{2(\dim H_i)^2}{\operatorname{rk}_{\mathbb{Z}} \operatorname{End}_{\mathbb{C}}(H_i)}.$$

Let $S \subset \Omega_H$ be a finite subset, and suppose that $S \not\subset \Omega_{H'}$ for every strict abelian subvariety $H'$ of $H$. Then

$$\dim H \le \operatorname{Card}(S)\,\nu(H).$$

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md)
- [The exponential and the lattice of periods of a complex abelian variety](autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
- [Quotient of an abelian variety by an abelian subvariety](../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for the abelian subvarieties $H'$ of $H$
- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md),
  for the definition of a simple abelian variety

## Proof depends on

- [Poincaré's complete reducibility theorem](complete-reducibility/poincare-reducibility.md),
  for the decomposition of $H$ up to isogeny
- [Characterizations of isogenies of abelian varieties](../rigidity-line-bundles-and-duality/isogenies-over-a-field/characterizations-of-isogenies.md),
  for equality of dimensions under isogeny
- [Factorization of multiplication by the degree of an isogeny](complete-reducibility/multiplication-by-n-factors-through-an-isogeny.md),
  for the reverse isogeny in item 2
- [Reduced identity component of a closed subgroup](complete-reducibility/reduced-identity-component-of-a-subgroup.md),
  for the abelian subvariety $((\ker f)^0)_{\mathrm{red}}$ of $H$ for a homomorphism $f \colon H \to H_i$
- [Differential of a sum of homomorphisms](../flatness-and-etaleness-criteria-steps/differential-of-a-product-of-morphisms.md),
  for additivity of the differential at the origin
- [Homomorphism groups of abelian varieties are finitely generated](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/finite-generation-of-homomorphism-groups.md),
  for the finite $\mathbb{Z}$-rank of $\operatorname{End}_{\mathbb{C}}(H_i)$
- [Homomorphisms from simple abelian varieties](../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-from-simple-abelian-varieties.md),
  for the fact that every nonzero endomorphism of $H_i$ is an isogeny (item 2)
- [Tower law for free modules](../../../LinearAlgebra/bases-and-dimension/tower-law.md),
  for dimensions of $\Omega_{H_i} \otimes \mathbb{Q}$ over $\mathbb{Q}$ and over $\operatorname{End}_{\mathbb{C}}(H_i) \otimes \mathbb{Q}$
- [A linearly independent family is no larger than a finite spanning set](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/linear-independent-le-span.md),
  for the cardinality bound on linearly independent families in $(\Omega_{H_i} \otimes \mathbb{Q})^S$
  over $\operatorname{End}_{\mathbb{C}}(H_i) \otimes \mathbb{Q}$

## Expansion

- Invariance of $\nu(H)$ under isogeny (Gaudron and Rémond 2014, §8, p. 2091).
- The inequality $\nu(A) \le \nu(B)$ for an abelian subvariety $A$ of a complex abelian variety $B$ (Gaudron and Rémond 2014, §8, p. 2091).
- The rank formula $\operatorname{rk}_{\operatorname{End}_{\mathbb{C}}(A)} \Omega_A = 2\dim A / \operatorname{rk}_{\mathbb{Z}}(\operatorname{End}_{\mathbb{C}}(A))$ for a simple complex abelian variety $A$ (Gaudron and Rémond 2014, §8, proof of Lemme 8.1, pp. 2091–2092).

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108, <https://doi.org/10.1215/00127094-2782528>: §8, pp. 2091–2092: the invariant $\nu$, p. 2091; Lemme 8.1, pp. 2091–2092.
