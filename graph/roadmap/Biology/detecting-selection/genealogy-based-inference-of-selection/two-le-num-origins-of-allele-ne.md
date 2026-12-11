# Two alleles prove a soft sweep

Let `S` be a finite type, `O` a type with decidable
equality, `α` a type, `origin : S → O` and `allele : O → α` the allele that each mutation event
creates. If sequences `s t : S` satisfy `allele (origin s) ≠ allele (origin t)`, then
`2 ≤ numOrigins origin`.

## Sources

- Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Results, *Estimating Nₑ from the frequency of soft sweeps* (two-codon samples are certain soft sweeps).
