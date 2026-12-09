# Overlap-graph arcs of a substring-free read set

For a substring-free set `R` and reads
`r t ∈ R`, `(r, t, ℓ)` is an arc (`IsSPM R r t ℓ`) exactly when the length-`ℓ` suffix of `r` is a
nonempty prefix of `t` (`OverlapMatch r t ℓ`, `0 < ℓ`), except for the overlap of a read with itself
along the whole read.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2 (overlaps and Definition 2) and Section 3, Definition 4 (seeds are proper substrings).
