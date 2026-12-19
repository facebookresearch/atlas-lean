# Parametric and composite shape abstraction

*Composite shape abstraction* extends linked-list symbolic heaps to nested and cyclic data structures—such as lists of lists, doubly linked lists with parent pointers, and trees with linked leaves—by parameterizing inductive segment predicates over arbitrary element-shape predicates or three-valued instrumentation predicates.

In higher-order separation-logic shape abstraction, a parameterized list segment $\mathrm{ls}\,\Lambda\,(x, y)$ is indexed by a binary spatial predicate $\Lambda(a, b)$ describing each node together with its nested substructures:

$$\mathrm{ls}\,\Lambda\,(x, y) \iff (x = y \land \mathrm{emp}) \lor \exists z.\, (x \neq y \land \Lambda(x, z) \ast \mathrm{ls}\,\Lambda\,(z, y)).$$

Instantiating $\Lambda$ with another list segment yields acyclic or cyclic lists of lists, while binary or doubly linked segment parameters capture Linux/Windows kernel intrusive lists (where list links are embedded inside containing structs). Complementarily, parametric three-valued shape analysis (TVLA) abstracts concrete heaps into bounded canonical three-valued structures via Kleene's logic $\{0, 1, 1/2\}$ and user-supplied instrumentation predicates tracking reachability, cyclicity, and sharing.

## Depends on

- [Symbolic heaps with list segments](../symbolic-heaps-and-bi-abduction/symbolic-heaps-with-list-segments.md)

## Proof depends on

None.

## Sources

- M. Sagiv, T. Reps and R. Wilhelm, "Parametric Shape Analysis via 3-Valued Logic", *ACM Transactions on Programming Languages and Systems* 24(3), 2002, pp. 217–298, [DOI 10.1145/514188.514190](https://doi.org/10.1145/514188.514190), Sections 2–5.
- J. Berdine, C. Calcagno and S. Ishtiaq, "SLAYER: Memory Safety for Systems-Level Code", *Proceedings of CAV 2011*, LNCS 6806, Springer, 2011, pp. 178–183, [DOI 10.1007/978-3-642-22110-1_15](https://doi.org/10.1007/978-3-642-22110-1_15), Section 2.
