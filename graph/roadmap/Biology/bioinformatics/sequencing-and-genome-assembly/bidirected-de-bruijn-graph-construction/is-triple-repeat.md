# Triple repeat

`IsTripleRepeat s A t₁ t₂ t₃` holds when `A` occurs in `s` at the three
positions (`MatchAt`), the three letters to the left of the occurrences are not all equal, the
three letters to the right are not all equal, and `t₁ + |A| ≤ t₂`, `t₂ + |A| ≤ t₃` and
`t₃ + |A| ≤ |s|`, so that the three copies follow one another inside `s` without overlapping. A
missing letter at either end of the sequence is the virtual start or end character, `leftChar`
and `rightChar` returning `none`.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", where a triple repeat of length `ℓ` occurs at `t₁, t₂, t₃` with `s_{t₁}^ℓ = s_{t₂}^ℓ = s_{t₃}^ℓ` and neither `s(t₁-1) = s(t₂-1) = s(t₃-1)` nor `s(t₁+ℓ) = s(t₂+ℓ) = s(t₃+ℓ)`.
