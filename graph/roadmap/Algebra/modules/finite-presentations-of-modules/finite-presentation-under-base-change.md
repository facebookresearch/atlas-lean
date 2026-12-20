# Finite presentation after extension of scalars

Let $R\to S$ be a homomorphism of commutative rings with identity and let $M$ be a finitely presented $R$-module. Give an $S$-module $N$ its compatible $R$-module structure. Suppose an $R$-linear map $u:M\to N$ exhibits $N$ as the extension of scalars of $M$: the $S$-linear map $S\otimes_R M\to N$ taking $s\otimes m$ to $s u(m)$ is an isomorphism. Then $N$ is finitely presented over $S$.

## Sources

- The Stacks Project, [Commutative Algebra, Lemma 10.14.2 (Tag 05G5)](https://stacks.math.columbia.edu/tag/05G5), revision 58aa52616ac4dd2abbe09658e4f090f126371076, part (2), for the tensor-product realization of scalar extension, taking the source algebra there to be the ground ring. The declaration accepts any realization by a base-change map.
- Mathlib: [FinitePresentation.of_isBaseChange](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L354 "FinitePresentation.of_isBaseChange").
