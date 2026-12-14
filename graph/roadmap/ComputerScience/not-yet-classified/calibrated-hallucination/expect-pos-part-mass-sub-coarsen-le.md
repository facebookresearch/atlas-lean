# Expect pos Part mass sub coarsen le

Lemma 2 for a finite mixture. Let `w` be a probability vector on a
finite type `ι`, each `p i` a probability vector on `Y`, `P` a partition of
`Y` (the same for every `i`), and `S ⊆ Y` nonempty. Writing
`q(A) = ∑ y ∈ A, q y` and `p_i^P` for the `P`-coarsening of `p i`,
`∑ i, w i * max (p_i(S) − p_i^P(S)) 0` is at most
`|Y \ S| * max_{y ∈ S} ∑ i, w i * p_i(y)`.
For `ν = ∑ i, w i δ_{p i}` this is the source's bound
`E_ν[(p(S) − p^Π(S))_+] ≤ |Y \ S| · max_{y ∈ S} E_ν[p(y)]`.
