# Each flanking nucleotide contributes a separate factor

For a substitution type `t`, a
context `ctx`, an offset `p` and a nucleotide `n'`, changing the nucleotide at `p` from `ctx p`
to `n'` multiplies the composite likelihood by the ratio of the two flanking factors at `p` and
leaves the other factors unchanged:

`λ_pos(ctx[p ↦ n']) · λ_{t,p,ctx p} = λ_pos(ctx) · λ_{t,p,n'}`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Results, "Context-dependent mutability of genomic positions", https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
