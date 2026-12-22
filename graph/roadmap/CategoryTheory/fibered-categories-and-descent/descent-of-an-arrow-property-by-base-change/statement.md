# Descent of an arrow property by base change: definition

Let $P,Q$ be properties of arrows of a category. The property $P$ descends along $Q$ if the following holds for every pullback square: given $g:Y\to Z$ and $f:X\to Z$ with $Q(f)$, if the projection $X\times_Z Y\to X$ has $P$, then $g$ has $P$.

Source: Mathlib, [`CategoryTheory.MorphismProperty.DescendsAlong`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/MorphismProperty/Descent.lean#L32 "CategoryTheory.MorphismProperty.DescendsAlong").
