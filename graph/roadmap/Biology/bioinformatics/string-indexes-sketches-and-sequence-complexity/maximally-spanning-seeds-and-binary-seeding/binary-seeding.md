# Binary seeding

Binary seeding on the query interval `[b, e)` is empty when `e ≤ b`.
Otherwise, with `p = ⌊(b + e) / 2⌋` and `(p₁, p₂) = maximallySpanningSpan Q R p`, it is the union of
the maximally spanning seeds at `p` and of binary seeding on `[b, p₁)` and on `[p₂, e)`. On the
whole query the interval is `[0, |Q|)`.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding" (paragraph "Binary seeding") and Supplementary Note 4. https://doi.org/10.1038/s41467-019-09977-2
