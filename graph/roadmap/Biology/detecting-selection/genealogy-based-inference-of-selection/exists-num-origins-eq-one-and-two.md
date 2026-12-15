# One allele is compatible with one origin and with two

Let `S` be a finite type with
`2 ≤ Fintype.card S`, `α` a type and `c : α`. There are `origin : S → Fin 2` and
`allele : Fin 2 → α` with `numOrigins origin = 1` and `allele (origin s) = c` for every `s : S`,
and there are such maps with `numOrigins origin = 2` and `allele (origin s) = c` for every
`s : S`.

## Sources

- Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Results, *Estimating Nₑ from the frequency of soft sweeps* (one-codon samples could be soft or hard).
