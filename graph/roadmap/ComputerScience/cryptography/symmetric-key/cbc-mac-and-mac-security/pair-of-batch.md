# The pair adversary of Lemma 7.1

**The pair adversary of Lemma 7.1** (Boneh and Shoup, proof of Lemma 7.1). Let `A` be a list
adversary with coins in `R`, let `Q` be a natural number and let `m₀` be a message. The pair
adversary has coins `(r, i, j) ∈ R × Fin Q × Fin Q`: it runs `A` on `r` and outputs the entries
at positions `i` and `j` of the list `A r`, with `m₀` in place of a position past its end.
