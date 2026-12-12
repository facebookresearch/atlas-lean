# The root map is an isomorphism of the underlying fields

Let $k$ be a field and $p$ its exponential characteristic (the positive characteristic, or $1$ in characteristic zero). Write $E$ for the copy of $k$ with structure map $a\mapsto[a^p]$, where $[b]$ denotes the copy of $b\in k$ in $E$.

The root map is the field isomorphism

$$\rho:k\xrightarrow{\ \sim\ }E,\qquad a\longmapsto[a].$$

It uses the unchanged field operations on the copy. It is an isomorphism of rings, not an assertion that the $k$-algebra structure map $a\mapsto[a^p]$ is surjective.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdjoinPthRoots.root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/AdjoinPthRoots.lean#L45 "AdjoinPthRoots.root").
