# Intermutation distance

For mutations listed in genomic order at positions
`p 0 < p 1 < p 2 < ⋯` of one chromosome, the intermutation distance of the mutation at `p (i + 1)`
is its distance to the mutation immediately before it,

`d i = p (i + 1) - p i`.

With positions numbered `p_1 < p_2 < ⋯` instead, `d i` is `d_{i+2} = p_{i+2} - p_{i+1}`. On `ℕ`
the subtraction is truncated, which changes nothing for increasing positions.

## Sources

- S. Nik-Zainal et al., *Mutational processes molding the genomes of 21 breast cancers*, Cell 149 (2012), 979–993, PMC3414841, Results, "Regional Hypermutation, Kataegis, Is Common in Breast Cancer", and Figure 3.
