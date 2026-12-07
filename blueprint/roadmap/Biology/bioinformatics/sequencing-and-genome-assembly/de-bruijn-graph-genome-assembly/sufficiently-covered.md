# Sufficient coverage of a circular string

For coverage parameters `l₁` and `l₂`, each of
the `|z|` intervals `i, i + 1, …, i + l₁ - l₂ - 1` of positions of `z` (`i < |z|`, positions read
modulo `|z|`) contains a position `s` at which a read `R j` of length at least `l₁` occurs. The
source assumes `l₁ > l₂`.

## Sources

- C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly", Bioinformatics 39(3) (2023), btad124, Section 2.3 (coverage assumption).
