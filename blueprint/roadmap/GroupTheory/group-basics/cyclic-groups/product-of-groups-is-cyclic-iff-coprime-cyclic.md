# A direct product of two groups is cyclic exactly when the factors are cyclic and their orders, taken to be $0$ when infinite, are coprime

Let $M$ and $N$ be groups. The [direct product](../products-and-standard-examples/direct-product-of-groups.md) $M \times N$ is [cyclic](cyclic-group.md) if and only if $M$ and $N$ are cyclic and $\gcd(|M|, |N|) = 1$, where the order of an infinite group is taken to be $0$ (so an infinite cyclic factor forces the other factor to be trivial). In particular, for positive integers $m,n$, $C_m \times C_n \cong C_{mn}$ when $\gcd(m, n) = 1$, where $C_j$ denotes a cyclic group of order $j$ for a positive integer $j$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), https://www.jmilne.org/math/CourseNotes/GT.pdf, Chapter 1, proof of Theorem 1.57, equation (13) (for the final sentence), and p. 13 for the notation $C_j$.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Group.isCyclic_prod_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L939 "Group.isCyclic_prod_iff"), in `Mathlib.GroupTheory.SpecificGroups.Cyclic`.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the concluding isomorphism of cyclic groups of equal order: [`mulEquivOfCyclicCardEq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L612 "mulEquivOfCyclicCardEq"), in `Mathlib.GroupTheory.SpecificGroups.Cyclic`.
