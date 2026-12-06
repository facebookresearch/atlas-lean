# Finite étale schemes over a separably closed field

Let $k$ be a separably closed field. The functor $Y \mapsto Y(k)$, the set of morphisms
$\operatorname{Spec} k \to Y$ over $\operatorname{Spec} k$, is an equivalence from the category
$\mathrm{F\acute{E}t}_{\operatorname{Spec} k}$ to the category of finite sets.

Every finite étale scheme $Y$ over $\operatorname{Spec} k$ is isomorphic to the constant scheme on
a finite set
([A finite étale scheme over a separably closed field is constant](../../../group-schemes/constant-group-schemes/finite-etale-iso-constant.md)),
whose $k$-points are the elements of that set
([Points Equiv Of Iso Constant](../../../group-schemes/constant-group-schemes/points-equiv-of-iso-constant.md));
morphisms of constant schemes over $\operatorname{Spec} k$ are the maps of their index sets.

## Expansion

Statement prerequisites:

- [Finite Étale Over](../../../not-yet-classified/etale-fibre-frobenius/finite-etale-over.md), for
  the category $\mathrm{F\acute{E}t}_{\operatorname{Spec} k}$
- [A finite étale scheme over a separably closed field is constant](../../../group-schemes/constant-group-schemes/finite-etale-iso-constant.md),
  for the decomposition of a finite étale scheme over $\operatorname{Spec} k$
- [Points Equiv Of Iso Constant](../../../group-schemes/constant-group-schemes/points-equiv-of-iso-constant.md),
  for the $k$-points of a scheme isomorphic to a constant scheme

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Example 58.5.1 (Tag 0BN8), $\textit{FÉt}_{\operatorname{Spec} k}$ is equivalent to the category
  of finite sets for $k$ separably algebraically closed; Lemma 29.37.7 (Tag 02GL), a scheme over a
  field $k$ is étale over $\operatorname{Spec} k$ exactly when it is a disjoint union of spectra of
  finite separable field extensions of $k$.
- Mathlib, at the revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` that `lake-manifest.json`
  pins: `AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed`, in
  `Mathlib/AlgebraicGeometry/Sites/EtalePoint.lean` (a point of a scheme étale over $S$ above a
  separably closed geometric point of $S$ lifts that geometric point).
