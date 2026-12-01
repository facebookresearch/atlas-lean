# Bicategorical adjunctions, mates and monads

Develop adjunctions in a bicategory with their original unit and counit and both triangle equations. For adjunctions f₀ ⊣ g₀ and f₁ ⊣ g₁, construct the mutually inverse mate maps between two-cells f₁a ⇒ bf₀ and ag₀ ⇒ g₁b, retaining the associators and unitors in the two pastings. Prove naturality and compatibility with pasting. A mate bijection alone does not assert that the mate of an invertible two-cell is invertible.

For an adjunction l ⊣ r, construct its monad with underlying endomorphism rl, the original unit, and multiplication obtained from rεl with the necessary associators. Construct monads and lax maps of monads: a map from (C₀,t₀) to (C₁,t₁) consists of m : C₀ → C₁ and φ : t₁m ⇒ mt₀, with the unit and multiplication compatibility diagrams. Two-cells between such maps satisfy the corresponding compatibility square. Include represented module actions t f ⇒ f in B(W,C), their induced functors under lax monad maps, and the induced natural transformations under two-cells of monad maps.

## Depends on

- [Bicategories and their two-cell composition](bicategories-and-two-cells.md)
- [Pseudofunctors, transformations and modifications](pseudofunctors-transformations.md)

## Expansion

1. Adjunction units, counits and both triangle laws.
2. Full mate/conjugate maps, inverse equations, naturality and pasting.
3. The induced monad, including the original counit in its multiplication.
4. Monads, represented module actions, lax maps of monads and their two-cells, with all unit and multiplication compatibility equations.

## References

- Niles Johnson and Donald Yau, [*2-Dimensional Categories*](https://doi.org/10.1093/oso/9780198871378.001.0001), Oxford University Press, 2021: Theorem 3.6.6 (pp. 93–94) for bicategorical pasting, Definition 6.1.1 and equations (6.1.2), Definition 6.1.12 and Lemma 6.1.13 (pp. 179–181), and Definition 6.4.2, Explanation 6.4.3 and Exercise 6.6.13 for monad maps and represented module actions (pp. 188–189). [Readable author version](https://arxiv.org/abs/2002.06055v3).
- Niels van der Weide, [*The Formal Theory of Monads, Univalently*](https://doi.org/10.46298/LMCS-21(1:16)2025), Logical Methods in Computer Science 21(1), 2025, 16:1–16:30: Definitions 3.1–3.4 for monads and their maps, Construction 4.11 for represented modules, and Construction 7.8 (pp. 16:23–16:24) for the monad induced by an adjunction in any bicategory. [Published version](https://arxiv.org/abs/2212.08515v7).
