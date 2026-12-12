# Span of the two extensions

The start reached at the position `i` by extending backwards
first and the end reached by extending forwards first. These are the least start and the greatest
end of the two query intervals of the procedure (`maximallySpanningSpan_eq_min_max`); the span
contains `i` (`maximallySpanningSpan_fst_le`, `lt_maximallySpanningSpan_snd`) and equals
`(S.begin, S.end)` for the output `S` whenever `S` is nonempty
(`seedsBegin_seedsEnd_maximallySpanning`).

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Binary seeding") and Supplementary Note 4. https://doi.org/10.1038/s41467-019-09977-2
