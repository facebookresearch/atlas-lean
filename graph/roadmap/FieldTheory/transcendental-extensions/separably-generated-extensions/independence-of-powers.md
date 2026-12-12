# Independent families of pth powers give a finite separating transcendence basis

Let $p$ be prime, let $k$ be a field of characteristic $p$, and let $K$ be a finitely generated field extension of $k$. Suppose that for every finite subset $A\subseteq K$ linearly independent over $k$, the indexed family $(a^p)_{a\in A}$ is still linearly independent over $k$. Then there exists a finite subset $B\subseteq K$ that is a transcendence basis for $K/k$ and for which $K/k(B)$ is separable algebraic.

Both independence tests use scalars from $k$, including the one after raising to the $p$th power.

## Sources

- The Stacks Project, *Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.44.2 (030W)](https://stacks.math.columbia.edu/tag/030W), the proof of (2) ⇒ (1) in the finitely generated case, for the implication from independence of powers to a separating basis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/SeparablyGenerated.lean#L287 "exists_isTranscendenceBasis_and_isSeparable_of_linearIndepOn_pow_of_essFiniteType").
