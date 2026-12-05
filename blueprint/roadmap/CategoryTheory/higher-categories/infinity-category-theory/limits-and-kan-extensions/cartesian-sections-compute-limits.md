# Cartesian sections compute limits

If p:E→K is classified by F:K^op→Cat∞, the infinity-category Γ_Cart(E/K) of Cartesian sections is naturally equivalent to $lim_{K^op}F$ in Cat∞.

## Proof sketch

For every test infinity-category D, a functor D→Γ_Cart(E/K) is equivalently a coherent family of functors D→F(k) commuting with all transport maps. Straightening identifies it with the cone to the diagram Fun(D,F(k)). The full functor-category mapping property, and hence its maximal core, is the defining limit property in Cat∞. The source marked-section restriction proof gives the same identification through a limit cone. The limit is in Cat∞, not Cat∞^op.

## Depends on

- [Cartesian fibrations classify contravariant category-valued diagrams](../functors-and-equivalences/fibrations-and-straightening/cartesian-fibration-classification.md)

## Proof depends on

- [The higher Yoneda embedding is fully faithful](../yoneda-and-presheaves/infinity-yoneda-fully-faithful.md)

## Sources

- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, Princeton, 2009 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Corollary 3.3.3.2 and Proposition 3.3.3.1; explicit K^op variance dictionary.
