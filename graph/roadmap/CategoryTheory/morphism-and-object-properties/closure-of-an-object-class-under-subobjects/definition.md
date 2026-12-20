# Membership descends along monomorphisms

Let $P$ be a property of objects of a category $C$. It is closed under subobjects if, for every monomorphism $i:X\to Y$ in $C$, $P(Y)$ implies $P(X)$. Here $i$ is monic when postcomposition with $i$ is injective on arrows from each fixed object.

Source: Mathlib, [`CategoryTheory.ObjectProperty.IsClosedUnderSubobjects`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/ObjectProperty/EpiMono.lean#L38 "CategoryTheory.ObjectProperty.IsClosedUnderSubobjects").
