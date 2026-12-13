# The reduction phase handles at most `n m²` arc-sets

Let `rs` be a list of `n` reads
without repetitions forming a substring-free set, `Γ` a list without repetitions of letters
containing every letter of every read, `m` a bound on the read lengths, and `Q` string queries that
answer faithfully for `rs` (`IsFaithful`). Then the clusters processed by the FSG algorithm hold at
most `n m²` arc-sets in total: each arc-set `(α, αβ, X)` is handled once, and `αβ` is a suffix of a
read with `β ≠ []`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 4 (the `O(nm²)` arc-sets managed by Algorithm 2).
