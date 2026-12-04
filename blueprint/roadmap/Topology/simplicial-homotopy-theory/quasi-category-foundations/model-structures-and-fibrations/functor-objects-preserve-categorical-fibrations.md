# Functor objects preserve categorical fibrations

For a categorical fibration p:C→E of quasi-categories and any simplicial set K, Fun(K,p):Fun(K,C)→Fun(K,E) is a categorical fibration.

## Proof sketch

A lifting problem against a categorical trivial cofibration i for Fun(K,p) is, by the simplicial exponential adjunction, a lifting problem for p against i×K. This product remains a monomorphism and a categorical equivalence, so p lifts it. This proves the full categorical-fibration lifting property.

## Depends on

- [Categorical fibrations are inner fibrations with equivalence lifting](categorical-fibration-criterion.md)
- [Functor objects into quasi-categories are quasi-categories](../quasi-categories-and-functors/functor-object-is-quasi-category.md)

## Proof depends on

- [Products preserve categorical equivalences](categorical-equivalences-preserved-by-products.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Theorem 2.2.5.1, Corollary 2.2.5.4 and Corollary 2.4.6.5; explicit exponential-adjunction derivation of the categorical lifting assertion.
