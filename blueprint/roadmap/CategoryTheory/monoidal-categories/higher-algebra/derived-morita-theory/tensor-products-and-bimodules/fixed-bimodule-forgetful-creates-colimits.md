# Fixed-algebra bimodule forgetful functors create colimits in a colimit-compatible target

Fix a universe U. If C admits U-small colimits and tensoring on either side preserves
them, then for fixed associative A,B the forgetful U_(A,B):Bimod_(A,B)(C)→C creates all
U-small colimits. In particular the same holds for left modules after setting B=1_C.

## Proof sketch

The published monadic presentation identifies the coherent monad T(X)=A⊗X⊗B, which
preserves the given colimits. Push forward a diagram’s complete T-action through its
underlying colimit to obtain the coherent action on that colimit. The free-bar mapping
formula writes its algebra mapping space as the totalization of Map_C(T^n(−),U(N));
powers of T preserve the colimit, so commuting these mapping limits proves the required
colimit universal property.

## Depends on

- [Forgetting a fixed-algebra bimodule is monadic](fixed-bimodule-forgetful-monadic.md)
- [Colimit in an infinity-category](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Monoidal infinity-category](../monoidal-categories-and-algebras/monoidal-infinity-category.md)

## Proof depends on

- [A monadic adjunction resolves every object by its free bar construction](../../../../higher-categories/infinity-category-theory/adjunctions-and-monadicity/monadic-free-bar-resolution.md)
- [Colimits in functor infinity-categories are pointwise](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Rune Haugseng, The higher Morita category of En-algebras, Geometry & Topology 21 (2017), DOI 10.2140/gt.2017.21.1631 — [checked edition](https://arxiv.org/pdf/1412.8459v3), Corollary 4.49; its displayed linear free/forgetful monad.
- Dennis Gaitsgory and Nick Rozenblyum, A Study in Derived Algebraic Geometry, Volume I, Mathematical Surveys and Monographs 221, AMS (2017), Chapter I.1 — [checked edition](https://people.mpim-bonn.mpg.de/gaitsgde/Book/HA.pdf), §3.7.7 proof, free-bar mapping reconstruction.
