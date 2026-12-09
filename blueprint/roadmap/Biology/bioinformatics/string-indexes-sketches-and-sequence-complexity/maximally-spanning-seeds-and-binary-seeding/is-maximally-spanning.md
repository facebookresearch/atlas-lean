# Maximally spanning seed sets

A finite set `S` of triples is maximally spanning for the
query position `i` when every element of `S` covers `i` and every seed `s'` of `Q` and `R` (an
element of `seeds Q R`) that covers `i` satisfies `S.begin ≤ s'.q` and `s'.q + s'.l ≤ S.end`: no
seed covering `i` starts before `S.begin` or ends after `S.end`.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding". https://doi.org/10.1038/s41467-019-09977-2
