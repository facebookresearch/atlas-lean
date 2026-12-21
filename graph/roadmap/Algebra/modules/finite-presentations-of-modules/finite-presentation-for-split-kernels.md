# Finite presentation of the kernel in a split sequence

Let $R$ be a ring with identity, and let $U,E,Q$ be left $R$-modules with $E$ finitely presented. Suppose $i:U\to E$ and $q:E\to Q$ are $R$-linear, $i$ is injective and $\operatorname{im}i=\ker q$. If a linear map $s:Q\to E$ satisfies $q\circ s=1_Q$, then $U$ is finitely presented.

## Sources

- The Stacks Project, [Commutative Algebra, Lemma 10.11.4 (Tag 0G8P)](https://stacks.math.columbia.edu/tag/0G8P), revision 58aa52616ac4dd2abbe09658e4f090f126371076, last paragraph of the proof, which uses that a direct summand of a finitely presented module is finitely presented. That source works over a commutative ring; the declaration uses a specified splitting and arbitrary left modules over a unital ring.
- Mathlib: [Module.finitePresentation_of_split_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L252 "Module.finitePresentation_of_split_exact").
