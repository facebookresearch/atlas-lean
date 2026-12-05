# Sifted colimits commute with finite products of spaces

For a small sifted infinity-category J, colim_J:Fun(J,Spaces)→Spaces preserves finite products, including the empty product.

## Proof sketch

Products preserve colimits separately. Iterated colimits of X(j)×Y(k) over J×J give (colim_J X)×(colim_J Y); cofinality of the diagonal identifies this with colim_J(X×Y). The classifying space of J is contractible, so the colimit of the constant terminal diagram is terminal. Induction gives all finite products.

## Depends on

- [Sifted infinity-category](sifted-infinity-category.md)
- [Colimit in an infinity-category](../infinity-colimit.md)

## Proof depends on

- [Products with a space preserve colimits](space-products-preserve-colimits.md)
- [Sifted indices are weakly contractible](sifted-index-is-weakly-contractible.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.5.8.6, Lemma 5.5.8.11 and Remark 5.5.8.12, pp503–504; separately colimit-preserving product and diagonal proof.
