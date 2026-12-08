# Quillen K-groups commute with filtered exact-category colimits

Let $I$ be a small nonempty filtered category and $i\mapsto\mathcal E_i$ a diagram of small exact categories and exact functors. Let $\mathcal E=\operatorname*{colim}_{i\in I}\mathcal E_i$ be the colimit of the underlying categories, with the exact structure induced by the sequences from the stages. Use compatible zero objects as basepoints. For each $n\ge 0$ the structure functors induce an isomorphism

$$
\operatorname*{colim}_{i\in I}K_n(\mathcal E_i)\xrightarrow{\;\cong\;} K_n(\mathcal E).
$$

## Proof sketch

The finite diagrams defining an exact category and the spans and relations in the $Q$-construction descend to a stage. Quillen’s §2(9) gives the induced exact structure and identifies the canonical comparison $\operatorname*{colim}_i Q\mathcal E_i\to Q\mathcal E$ as an isomorphism. In each degree the nerve is built from finite diagrams of composable arrows, so it commutes with this filtered colimit, and geometric realization preserves it. With the compatible zero basepoints, Quillen’s §1, Proposition 3, identifies the colimit of the $\pi_{n+1}$ of the classifying spaces with $\pi_{n+1}(BQ\mathcal E)$, via the maps from the stages.

## Depends on

- [Exact Category](../../../not-yet-classified/basic/exact-category.md)
- [Quillen K-theory of a small exact category](quillen-algebraic-k-theory.md)

## Proof depends on

- [Quillen’s Q-construction](quillen-q-construction.md)
- [Geometric realization of a simplicial object](../../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)

## Sources

- D. Quillen, *Higher Algebraic K-Theory: I*, in *Algebraic K-Theory I*, Lecture Notes in Mathematics 341, Springer, 1973, pp. 85–147 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Quillen-Higher-I.pdf), §2(9) and §1, Proposition 3.
