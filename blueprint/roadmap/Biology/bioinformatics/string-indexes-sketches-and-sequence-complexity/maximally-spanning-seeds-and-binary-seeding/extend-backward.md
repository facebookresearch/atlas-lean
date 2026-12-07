# Backward extension of an occurrence list

The index operation that extends a pattern by one
character on its left, on explicit occurrence lists: from a list `O` of offsets in the reference
`R`, keep the offsets `r > 0` with `R[r - 1] = c` and replace each by `r - 1`. Applied to the
occurrences of a pattern `s` it gives the occurrences of `c :: s`
(`mem_extendBackward_occurrences`).

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (the index functions and their extensions). https://doi.org/10.1038/s41467-019-09977-2
