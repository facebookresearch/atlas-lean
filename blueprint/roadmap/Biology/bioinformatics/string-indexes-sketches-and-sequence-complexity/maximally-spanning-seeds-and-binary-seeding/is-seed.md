# Seeds of a query and a reference

For a query `Q` and a reference `R`, lists over `α`, a
triple `s = (q, r, l)` is a seed when `l ≥ 1`, `q + l ≤ |Q|` and the window `Q[q, q + l)`, the list
`Q.extract q (q + l)`, matches `R` at the offset `r` (`MatchAt`): then `r + l ≤ |R|` and
`R[r, r + l) = Q[q, q + l)`.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding". https://doi.org/10.1038/s41467-019-09977-2
