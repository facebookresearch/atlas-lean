# Fibred functors: definition

A functor $p:E\to B$ is fibred if every arrow $f:R\to p(b)$ has a cartesian lift ending at $b$, for every object $b$ of $E$, and every composite of cartesian lifts is cartesian over the corresponding composite in $B$. Here cartesianness compares lifts of the same base arrow with the same target by unique factorisation through an arrow over the identity of the source of the base arrow.

Source: Mathlib, [`CategoryTheory.Functor.IsFibered`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/FiberedCategory/Fibered.lean#L63 "CategoryTheory.Functor.IsFibered").
