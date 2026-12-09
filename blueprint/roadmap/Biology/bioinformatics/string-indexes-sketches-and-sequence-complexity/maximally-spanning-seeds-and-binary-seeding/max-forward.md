# Maximal forward extension

From the query interval `[b, e)` and an occurrence list `O`,
extend by the query characters `Q[e]`, `Q[e + 1]`, … in turn (`extendForwardWhile` on `Q.drop e`)
while the extension is nonempty, stopping at the end of `Q` at the latest.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2
