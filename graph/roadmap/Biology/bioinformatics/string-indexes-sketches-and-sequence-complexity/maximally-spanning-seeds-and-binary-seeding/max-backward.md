# Maximal backward extension

From a query start `b` and an occurrence list `O`, extend by the
query characters `Q[b - 1]`, `Q[b - 2]`, …, `Q[0]` in turn with `extendBackward` while the extension
is nonempty. The extension stops at the start `0`, at a character whose extension is empty, which is
then not applied, or at once when `b - 1 ≥ |Q|`; the result is the final start and occurrence list.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Maximally spanning seeds") and Supplementary Note 3. https://doi.org/10.1038/s41467-019-09977-2
