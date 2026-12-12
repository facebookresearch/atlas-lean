# Bounds and domain consistency agree on Boolean interval capacities

For $n,d\ge 1$ and $1\le l\le u\le d$ with $u-l<n$, consider the single interval capacity constraint from the ALLDIFFERENT decomposition,

$$
\sum_{i=1}^{n} A_{ilu}\le u-l+1.
$$

For each $i$, let the current domain of $A_{ilu}$ be a nonempty subset of $\{0,1\}$. The capacity constraint is bounds consistent on these domains if and only if it is domain consistent on them.

## Depends on

- [Interval-membership decomposition](interval-membership-decomposition.md): gives the Boolean interval capacity constraint.
- [Bounds and range consistency](../bounds-and-range-consistency.md): defines bounds consistency in terms of endpoint supports.
- [Generalized arc consistency](../generalized-arc-consistency.md): defines domain consistency.

## Proof depends on

None.

## Sources

- C. Bessiere, G. Katsirelos, N. Narodytska, C.-G. Quimper and T. Walsh, [“Decompositions of All Different, Global Cardinality and Related Constraints”](https://www.ijcai.org/Proceedings/09/Papers/077.pdf), IJCAI 2009, §3, first sentence of the proof of Theorem 2, p. 421, for constraint (2).
