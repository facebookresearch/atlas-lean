# The span joins the two extension intervals

The span at the position `i` is the least start
and the greatest end of the two query intervals that the procedure reaches: the backward-first start
is at most the forward-first start, and the backward-first end is at most the forward-first end.

## Sources

- M. Schmidt, K. Heese, A. Kutzner, "Accurate high throughput alignment via line sweep-based seed processing", *Nature Communications* 10 (2019) 1939, Methods, "Seeding", Corollary 1 and its proof. https://doi.org/10.1038/s41467-019-09977-2
