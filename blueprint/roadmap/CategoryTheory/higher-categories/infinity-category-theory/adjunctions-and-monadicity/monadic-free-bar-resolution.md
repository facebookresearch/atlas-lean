# A monadic adjunction resolves every object by its free bar construction

For a monadic adjunction Free:C↔D:U and d∈D, the augmented simplicial bar B_n(d)=(Free
U)^(n+1)(d), n≥0, has augmentation |Bbullet(d)|≃d. Faces use the counit and degeneracies
use the unit. Its U-image is split by the unit at U(d); the realization therefore exists
and U preserves it.

## Proof sketch

The unit/counit identities construct all bar simplicial coherence and the extra
degeneracy after U. The underlying augmented diagram is an absolute colimit. Monadicity,
through the split-realization criterion, gives a realization in D preserved by U;
conservativity identifies its augmentation with d.

## Depends on

- [Comparison functor of an adjunction](monadic-comparison-functor.md)
- [Geometric realization of a simplicial object](../functors-and-equivalences/functors-and-adjunctions/simplicial-geometric-realization.md)
- [Split simplicial objects relative to a right adjoint](../functors-and-equivalences/functors-and-adjunctions/g-split-simplicial-object.md)

## Proof depends on

- [A split augmented simplicial object is an absolute colimit](../limits-and-kan-extensions/split-augmented-simplicial-colimit.md)
- [Barr–Beck–Lurie monadicity](barr-beck-lurie-monadicity.md)

## Sources

- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, Mathematical Surveys and Monographs 221, AMS (2017), Chapter I.1 — [checked edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §3.7.7 proof, free-algebra geometric realization, and §3.7.8.
- Emily Riehl and Dominic Verity, Homotopy coherent adjunctions and the formal theory of monads, Advances in Mathematics 286 (2016), 802–888, DOI 10.1016/j.aim.2015.09.011 — [checked edition](https://emilyriehl.github.io/files/adjunctions.pdf), Proposition 6.3.7 and Theorems 7.2.4/7.2.7.
