# Scott: P(omega) is a universal domain

The powerset of the natural numbers with its Scott topology contains every countably based domain as a retract, so a single domain suffices to interpret all of them.

**Theorem (Scott, 1976).** Let $P(\omega)$ be the powerset of the natural numbers ordered by inclusion, which is a countably based algebraic complete lattice whose compact elements are the finite sets. Then every countably based continuous lattice $D$ is a retract of $P(\omega)$: there are Scott-continuous maps $e : D \to P(\omega)$ and $p : P(\omega) \to D$ with $p \circ e = \mathrm{id}_D$. In particular the function space $[P(\omega) \to P(\omega)]$ is itself a retract of $P(\omega)$, so $P(\omega)$ is a reflexive object and provides a model of the untyped lambda calculus.

## Expansion

A formalization needs the Scott topology on $P(\omega)$, the characterization of its continuous functions by their graphs on finite sets, and an enumeration of the basis of the given domain. The retraction is built by encoding a basis element of $D$ as a natural number and representing an element of $D$ by the set of codes of basis elements way below it; continuity of both maps follows from the way-below characterization of continuity.

Reflexivity follows from the same encoding applied to graphs of continuous functions, which is the standard graph model construction.

Key unstated prerequisites needed before this node is ready for formalization:

- The Scott topology on $P(\omega)$ and the characterization of Scott-continuous maps by finite approximations.
- Countable bases of continuous lattices and the way-below relation on them.
- The encoding of basis elements by natural numbers and the resulting embedding-projection pair.

## Depends on

- [Continuous lattice](../../../../Order/fixed-points-domain-theory/continuous-lattices/is-continuous-lattice.md)

## Proof depends on

- [Scott's characterisation theorem for `P(ω)`](../../../../Order/fixed-points-domain-theory/scott-s-graph-model/mem-iff-exists-finset-of-scott-continuou.md)
- [Continuous lattice](../../../../Order/fixed-points-domain-theory/continuous-lattices/is-continuous-lattice.md)
- [Scott's continuity theorem for the graph model](../scott-continuous-denote.md)

## Sources

- D. S. Scott, Data types as lattices, SIAM Journal on Computing 5(3) (1976), 522–587, [https://doi.org/10.1137/0205037](https://doi.org/10.1137/0205037) (main theorems).
