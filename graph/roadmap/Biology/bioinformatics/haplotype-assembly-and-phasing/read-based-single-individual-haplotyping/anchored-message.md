# Anchored Message

For read data with nonempty covered rows and errors in `[0,1)`, start with zero.
At site `j`, hold the origin-one set `σ` on `R_j ∩ R_{j+1}` fixed, maximize over subsets
`U` of `R_j ∖ R_{j+1}` and alleles (`false` only at `j = 0`, either allele afterwards),
and add the site score to the previous message at the restriction of `σ ∪ U`.
The expression is defined for all natural indices and sets; a separator assignment has
`σ ⊆ separator D (j + 1)`. Source: Kuleshov (2014), §§4.2–4.3, first-site prior and Eq. (1).
