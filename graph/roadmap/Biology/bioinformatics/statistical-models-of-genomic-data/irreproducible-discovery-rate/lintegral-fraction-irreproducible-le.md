# Selecting findings controls the expected fraction of irreproducible ones

Let
`π₁ ∈ [0, 1]`, `σ ≠ 0` and `ρ ∈ (-1, 1]`, and let the findings `i : ι` be independent, each with
the joint law `P` of its label `K i` and its latent pair `z i` under the copula mixture model. If a
selection rule `sel`, which chooses a set of findings from their latent pairs (measurably), always
selects a set whose irreproducible discovery rate is at most `α`, then the expected fraction of
irreproducible findings in the selected set is at most `α`:

`E[#{i ∈ sel z | K i = 0} / #(sel z)] ≤ α`.
