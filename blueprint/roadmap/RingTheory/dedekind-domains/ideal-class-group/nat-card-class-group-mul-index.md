# The class number formula for an order (Conrad, Theorem 5.3)

For an order `O` of a number
field `K` with conductor `𝔠`,

$$h(O)\,[\mathcal{O}_K^\times : O^\times] = h(\mathcal{O}_K)\,
[(\mathcal{O}_K/\mathfrak{c})^\times : (O/\mathfrak{c})^\times],$$

where `h(O) = Nat.card (ClassGroup O)` and `h(𝒪_K) = Nat.card (ClassGroup 𝒪_K)`, the unit index is
the index of the image of `Oˣ` in `𝒪_Kˣ`, and the second index is that of the image of
`(O/(𝔠 ∩ O))ˣ` in `(𝒪_K/𝔠)ˣ`.

The proof is Conrad's: the exact sequence
`1 → 𝒪_Kˣ/Oˣ → (𝒪_K/𝔠)ˣ/(O/𝔠)ˣ → Cl(O) → Cl(𝒪_K) → 1` (5.7), from
`NumberField.IsOrder.classGroup_map_surjective`, `NumberField.IsOrder.range_residueClassHom`,
`NumberField.IsOrder.ker_residueClassHom` and
`NumberField.IsOrder.comap_range_residueUnitsMap`, with Lagrange's theorem.

## Sources

- K. Conrad, *The conductor ideal of an order*, Theorem 5.3 with its proof, p. 16, and the construction of (5.4)–(5.7), pp. 15–16.
