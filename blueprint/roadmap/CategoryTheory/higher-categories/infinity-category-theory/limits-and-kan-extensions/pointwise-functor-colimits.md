# Colimits in functor infinity-categories are pointwise

Let K,S be simplicial sets in the chosen ambient universe and C an infinity-category
admitting K-indexed colimits. Fun(S,C) admits K-indexed colimits, and an augmented
K-diagram there is a colimit diagram if and only if its evaluation at every vertex of S
is a colimit diagram in C. Taking opposites gives the corresponding pointwise limit
assertion.

## Proof sketch

The source first proves the fibrewise criterion for all sections of a Cartesian
fibration. Apply it to the product projection C×S→S, whose sections are Fun(S,C). The
given K-colimit size is unchanged by the possibly larger domain S.

## Depends on

- [Functor objects into quasi-categories are quasi-categories](../../../../Topology/simplicial-homotopy-theory/kan-quasi-category-foundations/quasi-category-foundations/quasi-categories-and-functors/functor-object-is-quasi-category.md)
- [Colimit in an infinity-category](infinity-colimit.md)
- [Limit in an infinity-category](infinity-limit.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 5.1.2.3 and Proposition 5.1.2.2, complete section proof.
