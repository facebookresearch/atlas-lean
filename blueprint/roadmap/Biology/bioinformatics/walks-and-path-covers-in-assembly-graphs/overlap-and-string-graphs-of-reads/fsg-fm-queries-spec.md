# FSG on the FM-index outputs the string graph

Let `rs` be a list of reads over a linearly
ordered alphabet, without repetitions and forming a substring-free set, `Γ` a list without
repetitions of letters containing every letter of every read, and `m` a bound on the read
lengths. Given only the FM-index `bwt (collectionText rs)` of the reads, without access to the
reads themselves, the FSG algorithm outputs row identifiers that, decoded by `rowRead rs`, are
exactly the arcs `(r, t, ℓ)` of the string graph (the irreducible arcs), each exactly once.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Theorem 7, and Section 4 (the algorithm operates only on the FM-index of the reads).
