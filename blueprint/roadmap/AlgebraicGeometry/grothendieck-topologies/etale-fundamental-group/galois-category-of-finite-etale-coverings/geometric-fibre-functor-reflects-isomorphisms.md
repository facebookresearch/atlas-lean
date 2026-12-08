# The geometric fibre functor reflects isomorphisms

Let $X$ be a connected scheme and $\bar x$ a geometric point of $X$. A morphism $f \colon Y \to Z$
of $\mathrm{F\acute{E}t}_X$ such that $F_{\bar x}(f) \colon F_{\bar x}(Y) \to F_{\bar x}(Z)$ is a
bijection is an isomorphism: the axiom (G 6), and Mathlib's `reflectsIsos` field of
`CategoryTheory.PreGaloisCategory.FiberFunctor`.

The morphism $f$ is finite étale, hence finite locally free, with a degree that is a locally
constant function on $Z$. Splitting $Z$ into its connected components, each of which maps onto $X$
and so contains a point over $\bar x$, the degree is $1$ at the points over $\bar x$ by the
bijectivity of $F_{\bar x}(f)$, hence $1$ everywhere, and a finite locally free morphism of degree
$1$ is an isomorphism.

## Depends on

- [The geometric fibre functor on finite étale coverings](geometric-fibre-functor-on-finite-etale-coverings.md),
  for $F_{\bar x}$

## Proof depends on

- [Connected finite étale coverings](connected-finite-etale-coverings.md), item 2, to reduce to a
  connected $Z$ that meets the fibre over $\bar x$

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.5 (Tag 0BNB), the last paragraph of its proof.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé V, the end of §3, p. 98 (the
  geometric number of points in a fibre of a finite étale morphism to a connected base is constant,
  and equal to $1$ exactly when the morphism is an isomorphism), and §4, axiom (G 6), p. 98.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins, `Mathlib/AlgebraicGeometry/Morphisms/FlatRank.lean`:
  `AlgebraicGeometry.Scheme.Hom.isLocallyConstant_finrank` (the rank of a finite flat morphism of
  finite presentation is locally constant) and `AlgebraicGeometry.Scheme.Hom.isIso_iff_finrank_eq`
  (a finite flat morphism is an isomorphism exactly when its rank is $1$).
