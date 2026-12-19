# Reindexing a tuple in positional coordinates

Let $U$ and $V$ be finite attribute sets, possibly empty, of sizes $n$ and $m$ respectively.
Write $[k]$ for the first $k$ natural numbers starting at zero, including $[0] = \varnothing$.
Fix bijections $p : U \to [n]$ and $q : V \to [m]$. For a set $D$ of values, write
$C_p(t) = t \circ p^{-1}$ for the positional tuple of a named tuple $t : U \to D$,
and use $C_q$ in the same way for tuples on $V$.

For every map $f : V \to U$ and every tuple $t : U \to D$,

$$
C_q(t \circ f) = C_p(t) \circ (p \circ f \circ q^{-1}).
$$

## Depends on

- [Finite set](../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Bijective function](../../../SetTheory/sets-functions-relations/functions-composition-and-inverses/bijective-function.md)
- [Reading a named tuple in column order](named-tuple-column-order.md)

## Sources

- Mathlib, [Equiv.arrowCongr_comp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Equiv/Defs.lean#L459-L461), with the three bijections $q$, $p$ and the identity on $D$.
