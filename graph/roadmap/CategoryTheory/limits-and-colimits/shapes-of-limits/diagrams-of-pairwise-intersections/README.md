# Diagrams of pairwise intersections

Let $U:S\to L$ be a family in a meet-semilattice $L$, regarded as a category with one arrow $a\to b$ when $a\le b$. The pairwise diagram sends an index $i$ to $U(i)$ and a pair $(i,j)$ to their meet $U(i)\wedge U(j)$, their greatest lower bound. Its two incidence arrows are the inequalities from that meet to the respective factors; identities map to identities.

## Idea

In a lattice of subsets, the meet of two subsets is their intersection. The diagram records both inclusions from every pairwise intersection, even when the two indices coincide.

## Statements

- [The diagram of singles and pairwise meets](the-diagram-of-singles-and-pairwise-meets.md) — `CategoryTheory.Pairwise.diagram`.
