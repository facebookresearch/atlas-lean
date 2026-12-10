# Correctness of the FSG algorithm on string queries

Let `rs` be a list of reads without
repetitions forming a substring-free set `R`, `Γ` a list without repetitions of letters
containing every letter of every read, `m` a bound on the read lengths, and `Q` string queries
that answer faithfully for `rs` with identifiers decoded by `dec` (`IsFaithful`). Then the FSG
algorithm `fsg Q Γ m`, decoded by `dec`, outputs exactly the arcs `(r, t, ℓ)` of the string graph
of `R` (the irreducible arcs), each exactly once.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Theorem 7, Corollary 4 and Lemmas 3, 5 and 6.
