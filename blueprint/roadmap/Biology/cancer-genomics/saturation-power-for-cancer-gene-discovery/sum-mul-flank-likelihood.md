# Reference-weighted flanking ratios sum to one

For a substitution type `t` with
`vtype t ≠ 0` mutations, an offset `p` at which every mutation of type `t` has exactly one
flanking nucleotide (`∑_n vseq t p n = vtype t`), and nonzero reference frequencies
`fref (ref t) p n ≠ 0`, the weighted sum of the flanking ratios, with the reference frequencies
as weights, is one: `∑_n fref (ref t) p n · λ_{t,p,n} = 1`.

## Sources

- F. Dietlein et al., Nat. Genet. 52 (2020), 208–218, Online Methods, "Statistical analyses to identify driver genes" (second step), https://doi.org/10.1038/s41588-019-0572-y (PMC7031046).
