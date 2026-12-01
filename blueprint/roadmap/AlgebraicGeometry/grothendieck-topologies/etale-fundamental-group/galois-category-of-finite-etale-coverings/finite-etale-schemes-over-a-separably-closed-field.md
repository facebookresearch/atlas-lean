# Finite étale schemes over a separably closed field

Let $k$ be a separably closed field. A scheme $Y$ étale over $\operatorname{Spec} k$ is a disjoint
union of copies of $\operatorname{Spec} k$, and it is finite étale over $\operatorname{Spec} k$
exactly when there are finitely many copies. The functor $Y \mapsto Y(k)$, the set of morphisms
$\operatorname{Spec} k \to Y$ over $\operatorname{Spec} k$, is an equivalence from the category
$\mathrm{F\acute{E}t}_{\operatorname{Spec} k}$ to the category of finite sets.

A scheme étale over a field is a disjoint union of spectra of finite separable field extensions,
and over a separably closed field each of these extensions is $k$ itself.

## Depends on

- [Finite Étale Over](../../../not-yet-classified/etale-fibre-frobenius/finite-etale-over.md), for
  the category $\mathrm{F\acute{E}t}_{\operatorname{Spec} k}$
- [Étale morphisms of schemes](../../../schemes-and-morphisms/etale-morphism-of-schemes.md), for
  étale morphisms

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
