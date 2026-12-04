# Small pieces of a filtered poset

Let κ<τ be infinite regular cardinals such that μ^ν<τ for every μ<τ and ν<κ (the source
condition τ≫κ). Every τ-filtered partially ordered set A is the union of its τ-small
κ-filtered subsets, and those subsets form a τ-filtered poset under inclusion.

## Proof sketch

Start with any τ-small subset B. Repeatedly adjoin upper bounds for every κ-small
subset, for κ stages. The power bound and regularity of τ keep every stage τ-small; the
union at stage κ is κ-filtered. Applying the same construction to the union of fewer
than τ such subsets gives an upper bound in the poset of small filtered subsets.

## Depends on

- [Kappa-filtered infinity-category](kappa-filtered-infinity-category.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [checked edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 5.4.2.8 and Lemma 5.4.2.10, pp421–422; exponent order visually checked.
