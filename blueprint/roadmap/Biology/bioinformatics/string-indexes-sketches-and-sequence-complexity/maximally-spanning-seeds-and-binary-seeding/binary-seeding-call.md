# Recursive calls of binary seeding

`BinarySeedingCall Q R J I` holds when binary seeding on
the interval `I = [b, e)`, with `b < e`, calls itself on the interval `J`: `J = [b, p₁)` or
`J = [p₂, e)`, where `(p₁, p₂)` is `maximallySpanningSpan Q R ⌊(b + e) / 2⌋`.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 2 and its proof. https://doi.org/10.1038/s41467-019-09977-2
