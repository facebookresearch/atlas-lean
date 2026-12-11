# Lookahead Trans

The look-ahead transition weights between adjacent loci. Founder origins are
pairs `(i, m) : Fin S × Fin 2` (founder `i`, haplotype `m`); founders are
zero-indexed, so the source's pair test (Eq. (12)) `⌈i₀ / 2⌉ = ⌈i₁ / 2⌉` on one-indexed
founders is `i₀.val / 2 = i₁.val / 2` here, and the source's mated pairs
`{2j - 1, 2j}` are `{2j - 2, 2j - 1}`. Given the recombination fraction `r`
at the gap and the pair-change probability `R`, the values are `(1 - r)^2 (1 - R)`
for staying on the same founder haplotype, `r (1 - r) (1 - R)` for switching
haplotype within the founder, `(1 / 2) r (1 - R)` for switching to the paired
founder, and `R / (2 (S - 2))` for moving to any founder haplotype outside the
pair.
