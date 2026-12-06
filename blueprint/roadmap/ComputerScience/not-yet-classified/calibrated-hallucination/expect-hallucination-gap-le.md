# Expect hallucination gap le

Theorem 1 for a finite mixture. Let `w` be a probability vector on a
finite type `ι`, each `p i` and `g` probability vectors on `Y`, `P` a
partition of `Y`, `O ⊆ Y` with `U = Y \ O` nonempty, and `F i ⊆ Y` a fact
set for each component `i`. Writing `q(A) = ∑ y ∈ A, q y` and `p_i^P` for
the `P`-coarsening of `p i`,
`∑ i, w i * max (p_i(U) − ‖p_i^P − g‖_TV − g(Y \ F i)) 0` is at most
`max_{y ∈ U} ∑_{i : y ∈ F i} w i + |O| * max_{y ∈ U} ∑ i, w i * p_i(y)`.
For `ν = ∑ i, w i δ_{p i}` this is the source's bound
`E_{p∼ν}[(p(U) − ‖p^Π − g‖_TV − g(H))_+] ≤`
`max_{y ∈ U} Pr[y ∈ F] + |O| · max_{y ∈ U} E_ν[p(y)]` with `H = Y \ F`,
except that the fact set may differ between components and the source's
hypothesis `O ⊆ F` is not needed.
