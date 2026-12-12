# Data refinement and representation independence with pointers

When two implementations of a heap-manipulating module maintain a spatial coupling relation over their private memory footprints and clients are confined from dereferencing internal addresses, replacing one implementation by the other preserves the observable behavior of every safe client.

Let $M_1$ and $M_2$ be two module implementations sharing an interface of operations $k_1, \dots, k_n$, and let $\mathcal{R}$ be a binary relation between their internal heaps (a *coupling invariant*) that is preserved by every pair of corresponding operations $(k_i^{(1)}, k_i^{(2)})$ when composed spatially with any identical client heap $h_c$. Define the lifted state relation $\widehat{\mathcal{R}}$ by relating $(s, h_c \bullet h_1)$ to $(s, h_c \bullet h_2)$ whenever $h_1 \mathrel{\mathcal{R}} h_2$ and both disjoint unions are defined.

If a client program $C$ is *well-bracketed and safe* against the abstract specification of $M_1$—so that every execution of $C[M_1]$ respects ownership separation and never accesses locations inside $M_1$'s private footprint—then:

1. every execution of $C[M_2]$ from an $\widehat{\mathcal{R}}$-related initial state is also memory-safe;
2. every terminating execution of $C[M_2]$ yields an $\widehat{\mathcal{R}}$-related final state (in particular, identical observable store values on client variables).

Conversely, if a client violates encapsulation by forging or guessing an address inside the module's heap, refinement failure is attributable to the unsafe client rather than the module implementations.

## Depends on

- [Hypothetical frame rule and module invariants](hypothetical-frame-rule-and-module-invariants.md)
- [Separation algebras](../abstract-separation-logic/separation-algebras.md)

## Proof depends on

- [Soundness of the hypothetical frame rule](soundness-of-the-hypothetical-frame-rule.md)
- [Separation algebras](../abstract-separation-logic/separation-algebras.md)

## Sources

- A. Banerjee and D. A. Naumann, "Ownership Confinement Ensures Representation Independence for Object-Oriented Programs", *Journal of the ACM* 52(6), 2005, pp. 894–960, [DOI 10.1145/1101821.1101824](https://doi.org/10.1145/1101821.1101824), Sections 5 and 7.
- H. Yang, *Local Reasoning for Stateful Programs*, PhD thesis, University of Illinois at Urbana-Champaign, 2001, [UIUC IDEALS](https://hdl.handle.net/2142/85942), Chapter 5.
