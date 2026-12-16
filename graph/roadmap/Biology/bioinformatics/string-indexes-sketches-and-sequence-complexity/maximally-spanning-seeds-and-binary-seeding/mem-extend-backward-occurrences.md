# Backward extension prepends a character

For every pattern `s` and character `c`, an offset
belongs to `extendBackward R c (occurrences s R)` exactly when it is an occurrence of `c :: s` in
`R`.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (the index functions and their extensions). https://doi.org/10.1038/s41467-019-09977-2
