# The remainders are shorter

For `b < e` and
`(p₁, p₂) = maximallySpanningSpan Q R ⌊(b + e) / 2⌋`, the remainders `[b, p₁)` and `[p₂, e)` have
total length `(p₁ - b) + (e - p₂)` less than `e - b`, with truncated subtraction, so that an empty
remainder has length `0`.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its proof. https://doi.org/10.1038/s41467-019-09977-2
