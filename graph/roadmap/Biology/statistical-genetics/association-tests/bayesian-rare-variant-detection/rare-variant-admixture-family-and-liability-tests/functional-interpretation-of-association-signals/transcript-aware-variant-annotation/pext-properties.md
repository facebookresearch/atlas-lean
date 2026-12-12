# Proportion expression across transcripts (pext)

**Proportion expression across transcripts (pext)** (Cummings et al. 2020, Results
and Methods): let `e_t ≥ 0` be the expression of `T` transcripts in a tissue with
`∑ e_t > 0` (the gene is expressed), and `S` the transcripts on which a variant has
the consequence of interest. Then `pext = (∑_{t ∈ S} e_t) / ∑_t e_t` lies in `[0, 1]`,
is invariant under rescaling all expression by `c > 0`, and equals the weighted
indicator sum `∑_{t ∈ S} w_t` with weights `w_t = e_t / ∑_s e_s` summing to one
(the Lean form of `∑_t w_t 𝟙{t ∈ S}`).

## Sources

- Cummings et al., Nature 581 (2020), 452–458, https://doi.org/10.1038/s41586-020-2329-2.
