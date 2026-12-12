# Each irreducible arc lies in the clusters of the suffixes of its extension

Let `rs` be a
list of reads without repetitions forming a substring-free set `R`, `Γ` a list without repetitions
of letters containing every letter of every read, `m` a bound on the read lengths, and `Q` string
queries that answer faithfully for `rs` with identifiers decoded by `dec` (`IsFaithful`). Then an
arc `(r, t, ℓ)` of the string graph of `R` with left extension `α = r.rdrop ℓ` belongs
(`arcInCluster`) to exactly the clusters `C(α), C(α[2:]), …, C(ε)` processed by the FSG algorithm,
one for each suffix of `α`: the extensions of the processed clusters containing it are a
permutation of `α.tails`, so there are exactly `|α| + 1` of them.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Lemma 3.
