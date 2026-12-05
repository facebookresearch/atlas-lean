# Complete and cocomplete category context

Fix a universe $w$. An ordinary category $\mathcal C$ is complete and cocomplete in $w$ if every diagram $F:I\to\mathcal C$ has both a limit and a colimit whenever the objects and hom sets of $I$ are $w$-small. A [limit](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md) is a universal cone over $F$; dually, a colimit is a universal cocone under $F$. The finite-limit and finite-colimit axioms alone do not assert existence for all these shapes.

## Depends on

- [Ordinary category](../../../../CategoryTheory/categories-and-functors/category.md)
- [Ordinary functor](../../../../CategoryTheory/categories-and-functors/functor.md)
- [Limit of a diagram](../../../../CategoryTheory/limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Sources

- E. Riehl, [*Category Theory in Context*](https://emilyriehl.github.io/files/context.pdf), Dover, 2016, Chapter 3 introduction, p. 82, and Definition 3.1.5, p. 83.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` — [`CategoryTheory.Limits.HasLimitsOfSize` and `CategoryTheory.Limits.HasColimitsOfSize`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/HasLimits.lean#L123-L145), with both shape universes set to $w$.
- E. Riehl, [*Categorical Homotopy Theory*](https://emilyriehl.github.io/files/cathtpy.pdf), Cambridge University Press, 2014, Definition 11.3.1, p. 138, for this hypothesis in the model-category context.
