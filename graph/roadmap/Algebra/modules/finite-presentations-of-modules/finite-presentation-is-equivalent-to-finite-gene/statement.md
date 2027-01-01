# Finite presentation is equivalent to finite generator and relation data

Let $A$ be a ring and $M$ a left $A$-module. Finite presentation means that some finite set of elements spans $M$ and the evaluation map from the free module on that set to $M$ has finitely generated kernel. This holds if and only if $M$ admits a presentation with finite generator and relation index sets: assigning the generators to elements of $M$ identifies the quotient of the free module by the span of the relation rows with $M$. The two finite index sets may be chosen in prescribed universes and may be empty.

Source: Mathlib, [`Module.finitePresentation_iff_exists_presentation`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/Presentation/Finite.lean#L42 "Module.finitePresentation_iff_exists_presentation").
