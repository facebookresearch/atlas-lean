# Zero-row weak equivalences detect all S-subquotients

Let $\mathcal C$ be a small category with cofibrations and weak equivalences satisfying the full Waldhausen gluing axiom. Let $A,B$ be source $S_n$ diagrams with the chosen zero object on the diagonal. For a natural transformation $f:A\to B$, the following are equivalent:

1. Every component $f_{ij}$ is a weak equivalence.
2. Every zero-row component $f_{0j}$ is a weak equivalence.

## Proof sketch

One implication restricts to $i=0$. For the other, $A_{ij}$ and $B_{ij}$ are the pushouts of $A_{0i}\to A_{0j}$ and $B_{0i}\to B_{0j}$ along their maps to zero. The map of these spans is a weak equivalence at both zero-row objects and at zero. Gluing therefore gives $f_{ij}$. Neither saturation nor the extension axiom is used.

## Depends on

- [Categories with cofibrations and weak equivalences without gluing](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Zero-object diagonal stage conditions](../is-stage.md)
- [The Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Algebraic and Geometric Topology, Lecture Notes in Mathematics 1126, Springer (1985),318–419 — [§§1.1–1.3, pp320–329; source scan493493972df2e5943ebf21e6dae9abe5991aff04b7f50f55d05810fc84d3325e](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II9.1/9.3; IV8.2–8.3.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
