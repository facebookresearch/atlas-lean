# Monomorphisms of finite étale coverings

Let $X$ be a scheme. A morphism $i \colon Y' \to Y$ of $\mathrm{F\acute{E}t}_X$ is a monomorphism
of $\mathrm{F\acute{E}t}_X$ exactly when it is an isomorphism of $Y'$ onto an open and closed
subscheme of $Y$. Then the complement $Y''$ of the image is again finite étale over $X$, and
$Y = Y' \sqcup Y''$ is a coproduct in $\mathrm{F\acute{E}t}_X$ with coprojections $i$ and the
inclusion of $Y''$: every monomorphism induces an isomorphism onto a direct summand, the second half
of the axiom (G 3), and Mathlib's `monoInducesIsoOnDirectSummand` field of
`CategoryTheory.PreGaloisCategory`.

If $i$ is a monomorphism of $\mathrm{F\acute{E}t}_X$, the diagonal $Y' \to Y' \times_Y Y'$ is an
isomorphism, so $i$ is a monomorphism of schemes; being étale, it is an open immersion; being finite
over the separated $Y$, it is closed.

## Depends on

- [Finite limits of finite étale coverings](finite-limits-of-finite-etale-coverings.md), for fibre
  products in $\mathrm{F\acute{E}t}_X$
- [Finite coproducts of finite étale coverings](finite-coproducts-of-finite-etale-coverings.md),
  for the coproduct $Y' \sqcup Y''$

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 58.5.5 (Tag 0BNB), its proof (a monomorphism of $\textit{FÉt}_X$ is the inclusion of an
  open and closed subscheme); Theorem 41.14.1 (Tag 025G), a universally injective étale morphism is
  an open immersion.
- A. Grothendieck, *Revêtements étales et groupe fondamental* (SGA 1), Lecture Notes in Mathematics
  224, Springer, 1971; read in the annotated edition of the Société Mathématique de France
  (Documents Mathématiques 3, 2003), arXiv:math/0206203v2: Exposé V, §4, axiom (G 3), p. 98.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `AlgebraicGeometry.IsOpenImmersion.of_flat_of_mono`, in
  `Mathlib/AlgebraicGeometry/Morphisms/FlatMono.lean` (a flat monomorphism locally of finite
  presentation is an open immersion).
