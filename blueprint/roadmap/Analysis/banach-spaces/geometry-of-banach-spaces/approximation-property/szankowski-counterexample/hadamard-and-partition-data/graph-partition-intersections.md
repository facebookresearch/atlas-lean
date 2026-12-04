---
declaration: theorem
---

# Counts and intersections of graph partitions

The graph construction gives exactly $q^4$ distinct regular partitions. Blocks from distinct graph partitions meet in at most $r^7=q^{7/16}$ points.

## Proof sketch

There are $r^{64}=q^4$ matrices. The block containing zero recovers the graph of $M$, so distinct matrices give distinct partitions. A common point solves $(M-N)x=b'-b$. A nonzero matrix entry determines one coordinate of $x$ from the other seven, giving at most $r^7$ solutions.

## Depends on

- [Regular partitions from finite-field matrix graphs](finite-field-regular-partitions.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Sublemma4,(5.4), full proof printed p105.
