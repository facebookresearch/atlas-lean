# The two-dimensional lexicographic optimum changes with probability at most $2/m$

Fix closed half-planes that make a two-dimensional linear program bounded for a canonical lexicographic objective, and let $R$ be a set of $m\ge 1$ additional closed half-planes whose order is uniformly random. For every fixed feasible set consisting of the fixed constraints and all of $R$, at most two members of $R$ have the property that deleting them changes the canonical optimum. Consequently, the probability that adding the last member of the random order changes the optimum is at most $2/m$.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)
- [Uniformly random rearrangement of a list](../../randomized-algorithms/average-case-running-time/uniform-permutation.md)

## Sources

- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: pp. 425–426 (after making the optimum canonical, at most $d$ constraints can change it when deleted, without a general-position assumption, and a uniformly random last constraint changes it with probability at most $d/m$); specialize to $d=2$.
