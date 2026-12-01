# Projective dimension of an object

Let $\mathcal C$ be an abelian category and $X$ an object of $\mathcal C$. Say $X$ has
projective dimension $< n$ if $\operatorname{Ext}^i(X, Y) = 0$ for all objects $Y$ and all
$i \ge n$. The *projective dimension* of $X$ is the infimum, in
$\{-\infty\} \cup \{0, 1, 2, \ldots, \infty\}$, of the $n$ such that $X$ has projective
dimension $< i$ for every natural number $i > n$.

## Remarks

- The projective dimension is $-\infty$ exactly when $X$ is zero ([`CategoryTheory.projectiveDimension_eq_bot_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Projective/Dimension.lean#L303 "CategoryTheory.projectiveDimension_eq_bot_iff")),
  $0$ exactly when $X$ is a nonzero projective object ([`CategoryTheory.projectiveDimension_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Projective/Dimension.lean#L332 "CategoryTheory.projectiveDimension_eq_zero_iff")), and
  $\infty$ exactly when no bound exists ([`CategoryTheory.projectiveDimension_ne_top_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Projective/Dimension.lean#L308 "CategoryTheory.projectiveDimension_ne_top_iff")).
- For a natural number $n$, the projective dimension is at most $n$ exactly when $X$ has projective dimension
  $< n + 1$ ([`CategoryTheory.projectiveDimension_le_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Projective/Dimension.lean#L295 "CategoryTheory.projectiveDimension_le_iff")), and in a category with enough projectives this holds
  exactly when $X$ has a projective resolution of length $n$
  ([`CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/HasFiniteResolution/Projective.lean#L32 "CategoryTheory.ObjectProperty.hasFiniteResolutionOfLength.iff_hasProjectiveDimensionLE")). So for a nonzero
  module $M$ over a ring $R$ it is the projective dimension $\operatorname{pd}_R M$, the least length of a
  projective resolution of $M$.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 10.109 (Rings of finite global dimension), Definition 10.109.2 and
  Lemma 10.109.8, <https://stacks.math.columbia.edu/tag/00O2>.
