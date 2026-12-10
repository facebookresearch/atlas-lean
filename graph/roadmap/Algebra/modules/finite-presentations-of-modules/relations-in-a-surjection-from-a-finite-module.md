# Finite generation of the kernel of a map onto a finitely presented module

Let $R$ be a ring with identity, $E$ a finitely generated left $R$-module, and $Q$ a finitely presented left $R$-module. If $q:E\to Q$ is $R$-linear and surjective, then $\ker q$ is a finitely generated submodule of $E$. The module $E$ need not be free or finitely presented.

## Related results

- [Testing finite presentation on a finite free cover](https://github.com/facebookresearch/atlas-lean/blob/6fc769f7f6cd18d72a7f8aa5ecf4b579ffc02d38/graph/roadmap/RingTheory/modules/nakayama-and-finite-modules/kernel-of-free-cover.md)

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (5.29), p. 29 and solution p. 178, for commutative rings with identity; the declaration allows noncommutative rings and left modules.
- The Stacks Project, [Commutative Algebra, Lemma 10.5.3 (Tag 0519)](https://stacks.math.columbia.edu/tag/0519), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (5), in short exact sequence form for commutative rings.
- Mathlib: [Module.FinitePresentation.fg_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L192 "Module.FinitePresentation.fg_ker").
