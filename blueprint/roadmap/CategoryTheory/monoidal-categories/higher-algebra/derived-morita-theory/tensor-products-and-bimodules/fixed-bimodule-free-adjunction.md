# Free fixed-algebra bimodules are left adjoint to forgetting

For associative algebras A,B in a monoidal infinity-category C, the underlying-object
functor U_(A,B):Bimod_(A,B)(C)→C has a left adjoint Free_(A,B). Its underlying value on
X is A⊗X⊗B, with the regular outer actions, and its unit inserts the units of A and B.

## Proof sketch

The source constructs the free bimodule on the underlying triple and then restricts to
the fixed-algebra fibre. Evaluation on the inserted unit and application of the two
commuting actions give the mapping-space adjunction and identify its displayed unit.

## Depends on

- [Bimodule object in higher algebra](bimodule-object.md)
- [Associative algebra in a monoidal infinity-category](../monoidal-categories-and-algebras/associative-algebra-in-monoidal-category.md)
- [Adjunction of infinity-categories](../../../../higher-categories/infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)

## Sources

- Rune Haugseng, The higher Morita category of En-algebras, Geometry & Topology 21 (2017), DOI 10.2140/gt.2017.21.1631 — [checked edition](https://arxiv.org/pdf/1412.8459v3), Corollaries 4.48 and 4.49(i), free adjunction and unit.
