# Raising the chosen root to a power recovers the embedded element

Let $k$ be a field of exponential characteristic $p$, with $p=1$ when $k$ has characteristic zero. Let $E$ be its one-step root field, $\iota:k\to E$ the structure map given in copy coordinates by $a\mapsto[a^p]$, and $\rho:k\to E$ the field isomorphism $a\mapsto[a]$.

For every $a\in k$,

$$\rho(a)^p=\iota(a)\quad\text{in }E.$$

The power is taken in the extension. What it recovers is the image of $a$ under the structure map; no $p$th root in the original field $k$ was assumed to exist.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [AdjoinPthRoots.root_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/PurelyInseparable/AdjoinPthRoots.lean#L50 "AdjoinPthRoots.root_pow").
