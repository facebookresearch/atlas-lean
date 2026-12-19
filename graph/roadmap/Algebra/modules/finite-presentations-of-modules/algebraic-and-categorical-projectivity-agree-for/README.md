# Algebraic and categorical projectivity agree for modules

Let $P$ be a left module over a ring $R$. Suppose the carrier of $R$ admits a bijective copy in the universe of $P$. The canonical linear map from the free $R$-module on the elements of $P$ to $P$ has a linear section if and only if $P$ is a projective object in the category of left $R$-modules in that universe. The latter means that a linear map from $P$ to the target of an epimorphism lifts through that epimorphism.

## Idea

In a module category epimorphisms are surjective linear maps. Lifting the identity through the free cover produces a section. In the other direction, one can lift on free generators first and then use the section to return to $P$.

Source: Mathlib, [`IsProjective.iff_projective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Category/ModuleCat/Projective.lean#L43 "IsProjective.iff_projective").

## Statements

- [Algebraic and categorical projectivity agree for modules](statement.md)
- [A functorial surjection from a free module on the underlying set](a-functorial-surjection-from-a-free-module-on-th.md) — This supplies projective modules and epimorphisms realizing the lifting diagrams in the criterion.
