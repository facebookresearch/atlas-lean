# Zero-row weak equivalences detect all S-subquotients

Let $\mathcal C$ be a small category with cofibrations and weak equivalences satisfying the full Waldhausen gluing axiom. Let $A,B$ be chosen-zero $S_n$ stages. For a natural transformation $f:A\to B$, the following are equivalent:

1. Every component $f_{ij}$ is a weak equivalence.
2. Every zero-row component $f_{0j}$ is a weak equivalence.

## Proof sketch

One implication restricts to $i=0$. For the other, $A_{ij}$ and $B_{ij}$ are the pushouts of $A_{0i}\to A_{0j}$ and $B_{0i}\to B_{0j}$ along their maps to zero. The map of these spans is a weak equivalence at both zero-row objects and at zero. Gluing therefore gives $f_{ij}$. Neither saturation nor the extension axiom is used.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [The full Waldhausen gluing axiom](../../../../CategoryTheory/not-yet-classified/waldhausen-gluing-axiom.md)
- [Chosen-zero S-stage categories](chosen-zero-stage-category.md)
- [Cofibrations and weak equivalences of S-stages](s-stage-cofibrations-and-weak-equivalences.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Gluing axiom Weq 2, §1.2, p. 326; componentwise weak equivalences in §1.3, p. 328](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II Definition 9.1.1; IV Definition 8.3](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
