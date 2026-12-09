# Injective dimension of an object

Let $\mathcal C$ be an abelian category and $X$ an object of $\mathcal C$. Say $X$ has
injective dimension $< n$ if $\operatorname{Ext}^i(Y, X) = 0$ for all objects $Y$ and all
$i \ge n$. The *injective dimension* of $X$ is the infimum, in
$\{-\infty\} \cup \{0, 1, 2, \ldots, \infty\}$, of the $n$ such that $X$ has injective
dimension $< i$ for every natural number $i > n$.

## Remarks

- The injective dimension is $-\infty$ exactly when $X$ is zero ([`CategoryTheory.injectiveDimension_eq_bot_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Injective/Dimension.lean#L301 "CategoryTheory.injectiveDimension_eq_bot_iff")),
  and $0$ exactly when $X$ is a nonzero injective object ([`CategoryTheory.injectiveDimension_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Abelian/Injective/Dimension.lean#L330 "CategoryTheory.injectiveDimension_eq_zero_iff")).
- [Baer's criterion](../../../Algebra/modules/baer-criterion.md) characterizes the injective modules, under the
  universe condition stated on that page.

## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 15.71 (Injective dimension), Definition 15.71.1 and Lemma 15.71.2,
  <https://stacks.math.columbia.edu/tag/0A5R>.
