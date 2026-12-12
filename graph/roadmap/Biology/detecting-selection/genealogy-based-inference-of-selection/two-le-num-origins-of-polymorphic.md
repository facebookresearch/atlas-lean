# A polymorphic sample has at least two origins

Let `S` be a finite type, `O` a type with
decidable equality, `origin : S → O` and `allele : O → Bool`, where `true` stands for allele `1`.
If the number `k` of `s : S` with `allele (origin s) = true` satisfies `0 < k` and
`k < Fintype.card S`, then `2 ≤ numOrigins origin`.

## Sources

- Pennings, Kryazhimskiy and Wakeley (2014), PLoS Genet. 10, e1004000, Results, *Estimating Nₑ from the frequency of soft sweeps*.
