---
declaration: theorem
---

# Diagonal sign isometries for the grouped corner tensors

Each boundary group's functional sum and deleted-child vector sum retain their norms under independent row-column signs.

## Proof sketch

Use diagonal cylinder sign unitaries on $H_0$ and their copywise lifts. Left and right multiplication give an isometric involution on $X$, and precomposition gives one on its full dual. On the coordinate with child fixed to $g$, extend its sign from the coarse prefix; on the other coordinate use the full index. This changes every summand by exactly the required sign, including all deleted children. Apply the involution twice.

## Depends on

- [Boundary groups for the tensor increment](boundary-group-data.md)

## Proof depends on

- [Diagonal operator lifts and compressions](../matrix-and-hilbert-foundations/diagonal-operator-lift.md)
- [Mixed prefix-corner families](../tensor-certificate-construction/mixed-corner-families.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica 147 (1981), 89–108 — [source edition](https://doi.org/10.1007/BF02392870), Proof of Lemma2,(3.9), printed p100.
