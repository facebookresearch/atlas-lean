# Monads, lax monad maps and represented modules

For an adjunction l ⊣ r in a bicategory B, construct the monad on its source with underlying endomorphism l ≫ r (written rl in functional order), its given unit, and multiplication obtained by whiskering the counit r ≫ l → 1 with l and r and inserting the associators. Construct monads and lax maps of monads: a map from (C₀,t₀) to (C₁,t₁) consists of m:C₀ → C₁ and φ:t₁m → mt₀ in functional composition order, with the unit and multiplication compatibility diagrams. Two-cells between such maps satisfy the corresponding compatibility square. Include represented module actions tf → f in B(W,C), their induced functors under lax monad maps, and the induced natural transformations under two-cells of monad maps.

## Depends on

- [Bicategory](bicategories-and-two-cells.md)
- [Pseudofunctor](pseudofunctors-transformations.md)
- [Adjunction in a bicategory](bicategorical-prerequisites/adjunctions.md)
- [Mate equivalence in a bicategory](bicategorical-prerequisites/mates.md)
- [Mates preserve vertical pasting](bicategorical-prerequisites/mates-vertical-pasting.md)
- [Mates preserve horizontal pasting](bicategorical-prerequisites/mates-horizontal-pasting.md)
- [Mates preserve a square of squares](bicategorical-prerequisites/mates-square-pasting.md)

## Expansion

1. The monad induced by an adjunction, retaining its unit, counit and the associators in the multiplication.
2. Monads and lax maps of monads with every unit and multiplication compatibility equation.
3. Two-cells between lax monad maps and their compatibility squares.
4. Represented module actions, their induced functors and the induced natural transformations.

## References

- Niles Johnson and Donald Yau, [*2-Dimensional Categories*](https://doi.org/10.1093/oso/9780198871378.001.0001), Oxford University Press, 2021: Definition 6.4.2, Explanation 6.4.3 and Exercise 6.6.13 for monad maps and represented module actions (pp. 188–189). [Readable author version](https://arxiv.org/abs/2002.06055v3).
- Niels van der Weide, [*The Formal Theory of Monads, Univalently*](https://doi.org/10.46298/LMCS-21(1:16)2025), Logical Methods in Computer Science 21(1), 2025, 16:1–16:30: Definitions 3.1–3.4 for monads and their maps, Construction 4.11 for represented modules, and Construction 7.8 (pp. 16:23–16:24) for the monad induced by an adjunction in any bicategory. [Published version](https://arxiv.org/abs/2212.08515v7).
