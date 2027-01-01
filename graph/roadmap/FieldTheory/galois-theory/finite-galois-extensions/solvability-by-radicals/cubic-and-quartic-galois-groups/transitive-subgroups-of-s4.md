# Transitive subgroups of the symmetric group on four letters

Let $S_4$ be the group of permutations of $\{1,2,3,4\}$, let $A_4$ be its subgroup of even permutations, and let

$$V=\{1,\ (12)(34),\ (13)(24),\ (14)(23)\},$$

where $1$ is the identity and $(ij)$ exchanges $i$ and $j$. Put $D=\langle(1234),(13)\rangle$, a dihedral group of order $8$, and $C=\langle(1234)\rangle$, a cyclic group of order $4$. Let $G$ be a subgroup of $S_4$ whose action on $\{1,2,3,4\}$ is transitive: for any two letters some element of $G$ takes the first to the second. Then $G$ is conjugate in $S_4$ to exactly one of $S_4$, $A_4$, $D$, $C$ and $V$, and in each case the intersection $G\cap V$ and its index in $G$ are as follows:

| $G$ is conjugate to | $G\cap V$ | $[G:G\cap V]$ |
| --- | --- | --- |
| $S_4$ | $V$ | $6$ |
| $A_4$ | $V$ | $3$ |
| $D$ | $V$ | $2$ |
| $C$ | a subgroup of order $2$ | $2$ |
| $V$ | $V$ | $1$ |

Since $S_4$, $A_4$ and $V$ are normal in $S_4$, a subgroup conjugate to one of them is equal to it.

## Depends on

- [Symmetric group: the group of permutations of a set](../../../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)
- [Alternating group on a finite set](../../../../../GroupTheory/permutation-groups/symmetric-groups/alternating-group.md)
- [Transitive action](../../../../../GroupTheory/permutation-groups/group-actions/transitive-action.md)
- [Dihedral group](../../../../../GroupTheory/group-basics/products-and-standard-examples/dihedral-group.md), for the description of $D$
- [Cyclic group](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md), for the description of $C$

## Proof depends on

- [Orders of the transitive subgroups of the symmetric group on four letters](orders-of-transitive-subgroups-of-s4.md)
- [The transitive subgroups of order four of the symmetric group on four letters](transitive-subgroups-of-order-four-in-s4.md)
- [Intersections of the transitive subgroups of the symmetric group on four letters with the Klein group](intersections-of-transitive-subgroups-of-s4-with-v.md), for the table
- [Orbit–stabilizer formula: the length of an orbit is the index of a stabilizer](../../../../../GroupTheory/permutation-groups/group-actions/orbit-stabilizer-formula.md)
- [Lagrange's theorem](../../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [The alternating group is the only subgroup of index two of the symmetric group](../../../../../GroupTheory/finite-simple-groups/composition-series-and-the-holder-program/the-alternating-group-is-the-only-subgroup-of-index-two.md), for order $12$
- [Sylow p-subgroups are conjugate](../../../../../GroupTheory/sylow-and-hall-subgroups/sylow-theorems/sylow-subgroups-are-conjugate.md), for order $8$
- [The kernel of the action on the three pairings of four letters](four-letter-pairing-action-kernel.md), for the normality of $V$
- [Two permutations of a finite set are conjugate if and only if they have the same cycle type](../../../../../GroupTheory/permutation-groups/symmetric-groups/conjugate-permutations-have-same-cycle-type.md), for order $4$

## Expansion

The three separate statements, the possible orders, the transitive subgroups of order $4$ and the intersections with $V$, have pages of their own, listed above. It remains to compare the table with the page of the lecture notes cited below.

## Sources

- The main result is derived here.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 4, p. 51, the transitive subgroups of $S_4$ and their intersections with $V$ (not read; unverified).
