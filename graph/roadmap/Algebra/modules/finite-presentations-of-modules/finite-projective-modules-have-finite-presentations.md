# A finite projective module is finitely presented

Let $P$ be a projective left module over a ring $R$ with identity. If a finite set generates $P$ over $R$, then $P$ admits a finite presentation over $R$. Commutativity and a Noetherian hypothesis are not required.

## Sources

- The Stacks Project, [Commutative Algebra, Lemma 10.78.2 (Tag 00NX)](https://stacks.math.columbia.edu/tag/00NX), revision 58aa52616ac4dd2abbe09658e4f090f126371076, (2) implies the finite-presentation part of (1), via (3), for commutative rings. The result for left modules over arbitrary rings is the scope of the declaration.
- Mathlib: [Module.finitePresentation_of_projective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/FinitePresentation.lean#L162 "Module.finitePresentation_of_projective").
