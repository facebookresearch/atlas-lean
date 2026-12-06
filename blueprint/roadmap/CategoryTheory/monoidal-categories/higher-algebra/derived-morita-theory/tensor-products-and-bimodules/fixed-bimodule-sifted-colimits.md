# Fixed-algebra bimodule colimits are created for monoidal sifted diagrams

For fixed associative algebras A,B in a monoidal infinity-category C and a sifted
simplicial set K, a diagram in Bimod_(A,B)(C) has a colimit created by its
underlying-object functor whenever its underlying K-diagram has a colimit in C preserved
by tensoring with every object on either side.

## Proof sketch

Apply the source’s sifted operadic-algebra colimit criterion. Since K is weakly
contractible, the two fixed algebra diagrams remain constant at their colimits, so the
resulting colimit lies in the fixed-(A,B) fibre and is detected there.

## Depends on

- [Bimodule object in higher algebra](bimodule-object.md)
- [Colimit in an infinity-category](../../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)

## Sources

- Rune Haugseng, The higher Morita category of En-algebras, Geometry & Topology 21 (2017), DOI 10.2140/gt.2017.21.1631 — [checked edition](https://arxiv.org/pdf/1412.8459v3), Proposition 4.44, Corollary 4.45 and Corollary 4.49(ii), complete proofs.
