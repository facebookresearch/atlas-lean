# Orbit of a point under a group action

Let a group (or monoid) $G$ [act](group-action.md) on a set $X$ and let $x \in X$. The *orbit* of $x$ is $G \cdot x = \{g \cdot x : g \in G\}$.

**Remark (not part of the linked definition).** For a group, the orbits [partition](orbits-partition.md) $X$, and the orbit of $x$ is the smallest $G$-stable subset containing $x$. It contains $x$ and is $G$-stable by `MulAction.mem_orbit_self` and `MulAction.smul_orbit_subset`; any $G$-stable subset containing $x$ contains every $g\cdot x$, which proves minimality.

## Sources

- At the Mathlib revision below, membership of the starting point and stability are `MulAction.mem_orbit_self` and `MulAction.smul_orbit_subset` in `Mathlib.GroupTheory.GroupAction.Defs`.
- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 4, section "Orbits", p. 58.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulAction.orbit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/GroupAction/Defs.lean#L48 "MulAction.orbit"), in `Mathlib.GroupTheory.GroupAction.Defs`.
