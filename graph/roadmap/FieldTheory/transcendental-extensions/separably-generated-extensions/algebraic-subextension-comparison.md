# Algebraic separability from the finitely generated subextension test

Let $K/k$ be any field extension. The following assertions are equivalent:

- Each element of $K$ is separable algebraic over $k$.
- The extension $K/k$ is algebraic, and every intermediate field finitely generated as a field over $k$ is separably generated over $k$.

This tests every finitely generated intermediate field, without assuming that the whole extension has a finite generating set.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Definition 10.42.1 (030O)](https://stacks.math.columbia.edu/tag/030O), part (2), for the quantifier on intermediate fields. The pinned equivalence includes algebraicity of the entire extension as a separate conjunct.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.isSeparable_iff_isTranscendentalSeparable_and_isAlgebraic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/TranscendentalSeparable.lean#L75 "Algebra.isSeparable_iff_isTranscendentalSeparable_and_isAlgebraic").
