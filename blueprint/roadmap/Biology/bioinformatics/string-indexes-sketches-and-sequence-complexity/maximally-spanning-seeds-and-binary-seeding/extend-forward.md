# Forward extension of an occurrence list

The index operation that extends a pattern of
length `n` by one character on its right, on explicit occurrence lists: keep the offsets `r` of `O`
with `R[r + n] = c`. Applied to the occurrences of a pattern `s`, with `n = |s|`, it gives the
occurrences of `s ++ [c]` (`mem_extendForward_occurrences`).

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (the index functions and their extensions). https://doi.org/10.1038/s41467-019-09977-2
