# Exchanging the gaps of a triple repeat

Let a word read
`c₀ ++ A ++ d₁ ++ A ++ d₂ ++ A ++ c₃`, so that the factor `A` occurs three times, and let `L`
satisfy `1 ≤ L` and `L - 1 ≤ |A|`. Exchanging the gap `d₁` between the first two occurrences
with the gap `d₂` between the last two permutes the list `kmers L` of length-`L` factors: the
two words have the same `L`-mers with the same multiplicities.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Theorem 1 and the paragraph introducing triple repeats, where three unbridged copies of a triple repeat allow the exchange analogous to that of Figure 4.
