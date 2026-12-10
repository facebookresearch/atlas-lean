# Occurrence of a string in a circular string

`OccursAt z x s`: the list `x` is the
substring of the circular string `z` that starts at position `s` (positions start at `0`) and runs
on through `z z z ⋯`, that is, `x[t] = z[(s + t) mod |z|]` for every `t < |x|`. It may be longer
than `z`.

## Sources

- C. Jain, "Coverage-preserving sparsification of overlap graphs for long-read assembly", Bioinformatics 39(3) (2023), btad124, Section 2.1 (the substrings `z[i : j]` of a circular string, with `j` possibly beyond `|z|`).
