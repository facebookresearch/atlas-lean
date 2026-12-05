# E-graph

An e-graph is a triple `(U, M, H)` where `U` is a union-find structure
storing an equivalence relation `≡_id` on the e-class ids, the e-class map `M` maps e-class ids
to e-classes with `a ≡_id b` if and only if `M[a] = M[b]`, and the hashcons `H` maps e-nodes to
e-class ids (a partial map: `H n = none` when `n` is not a key).
