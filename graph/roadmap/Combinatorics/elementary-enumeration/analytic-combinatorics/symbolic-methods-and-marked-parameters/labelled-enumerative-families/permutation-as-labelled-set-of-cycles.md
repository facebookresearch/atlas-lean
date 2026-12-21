# Permutations as labelled sets of cycles

Let $\mathcal Z$ be the labelled atomic class and $\mathrm{CYC}(\mathcal Z)$ the labelled class of its cycles: a cycle of $j\ge1$ atoms has size $j$, and a fixed point is a cycle of one atom. For every $n\ge0$ there is a bijection from the permutations of $[n]$ onto the objects of size $n$ of $\mathrm{SET}(\mathrm{CYC}(\mathcal Z))$ under which the components of the set are the cycles of the permutation, fixed points included: a component of size $j$ is a cycle of length $j$.

Consequently, for $d\ge1$, give a cycle of length $j$ the parameter $e_j\in\mathbb N^d$ if $j\le d$ and $0$ if $j>d$. The parameter of $\mathrm{SET}(\mathrm{CYC}(\mathcal Z))$ inherited from it is, on the permutation $\sigma$, the vector $(m_1(\sigma),\ldots,m_d(\sigma))$, where $m_j(\sigma)$ counts the cycles of length $j$ of $\sigma$, fixed points included.

## Depends on

- [Labelled atomic class](../labelled-symbolic-method/labelled-atomic-class.md)
- [Cycle construction on a labelled class](../labelled-symbolic-method/labelled-cycle-construction.md)
- [Set construction on a labelled class](../labelled-symbolic-method/labelled-set-construction.md)
- [Compatibility of a parameter with labels](../labelled-marked-generating-functions/label-compatible-parameter.md)
- [Inheritance of a parameter under labelled constructions](../labelled-marked-generating-functions/inherited-labelled-parameter.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)

## Proof depends on

- [Every permutation of a finite set is a product of disjoint cycles in exactly one way](../../../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/disjoint-cycle-decomposition.md)
- The orbits of a permutation $\sigma$ of $[n]$ partition $[n]$. On an orbit $O$, the arrangement $x\mapsto\sigma(x)$ is a cyclic arrangement of $O$: the rotation class of the list $(x,\sigma x,\sigma^2x,\ldots)$ for any $x\in O$. An orbit with one element is a fixed point, a cycle of one atom, and the other orbits are the supports of the cycle factors of $\sigma$.
- Conversely a set partition of $[n]$ with a cyclic arrangement on each block defines $\sigma$ by sending each element to its successor in the arrangement of its block. The two maps are inverse to each other. Replacing the labels of a block by their order-preserving reduction turns its cyclic arrangement into a cycle of atoms, which is how the set construction places the components.
- The size of a component is the number of elements of its orbit, which is the length of the cycle, so the number of components of size $j$ is $m_j(\sigma)$, and the inherited parameter, the sum of the parameters of the components, is $(m_1(\sigma),\ldots,m_d(\sigma))$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.4.1, Fig. II.7 and Eq. (36), p. 120 (a permutation as a set of cycles)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, Example III.9, p. 175 (permutations as $\mathrm{SET}(\mathrm{CYC}(\mathcal Z))$ with marked cycle lengths)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
