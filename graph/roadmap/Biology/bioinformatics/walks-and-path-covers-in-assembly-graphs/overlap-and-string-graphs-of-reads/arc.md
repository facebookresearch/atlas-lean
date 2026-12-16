# Arc of an overlap graph

An arc is a triple `(r, t, ℓ)`, read as an arc from `r` to `t`
with overlap length `ℓ`; it is an arc of the overlap graph of `R` when `IsSPM R r t ℓ`. Two reads
with several overlaps give one arc per overlap length, one for each seed `S` of the construction.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 2, Definition 2, and Section 3, Definition 4 (seeds).
