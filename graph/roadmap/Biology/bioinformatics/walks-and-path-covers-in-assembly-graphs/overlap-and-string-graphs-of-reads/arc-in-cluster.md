# Arc in a cluster

`arcInCluster dec r t ℓ (α, C)` holds when the arc `(r, t, ℓ)` belongs to
an arc-set `(α, αβ, X)` of the cluster `C` of extension `α`, stored as the pair `(β, X)`: the
overlap `β` has length `ℓ` and is a prefix of `t`, the string `αβ` is a suffix of `r`, and an
identifier of `X` decodes to `t` under `dec`.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "FSG: Fast String Graph Construction for De Novo Assembly of Reads Data", arXiv:1604.03587v2 (2017), Section 3, Definition 1 (arcs of an arc-set) and the clusters `C(α)` of Algorithm 2.
