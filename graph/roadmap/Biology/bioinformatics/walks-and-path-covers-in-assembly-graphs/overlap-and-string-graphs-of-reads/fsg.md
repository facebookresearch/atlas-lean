# The FSG algorithm

`fsg Q Γ m` runs Algorithm 1 and then Algorithm 2 of the source on the
string queries `Q`, the alphabet `Γ` and the read-length bound `m`: Algorithm 1 lists the potential
overlaps `β` and the basic arc-sets `ARC(ε, β, listpref β)` of those with `pref(β) > 0`; Algorithm
2 processes clusters `C(α)` of arc-sets `(α, αβ, X)` with a common extension `α`, starting from
`C(ε)`. In a cluster, each arc-set with `substr(αβ) = pref(αβ) = suff(αβ) > 0` (terminal) outputs
the arcs `(o, x, |β|)` from the identifier `o` of the read `αβ` to each `x ∈ X`, and `D` collects
their destinations; every other arc-set with `suff(cαβ) > 0` goes to the cluster `C(cα)` as
`(cα, cαβ, X \ D)`. The output is a list of arcs `(origin, destination, overlap length)` of read
identifiers; the stack of clusters of the source is the recursion.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Algorithms 1 and 2.
