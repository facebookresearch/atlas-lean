# The irreproducible discovery rate is the expected fraction of irreproducible findings

Let `π₁ ∈ [0, 1]`, `σ ≠ 0` and `ρ ∈ (-1, 1]`, and let the findings `i : ι` be independent, each
with the joint law `P` of its label `K i` and its latent pair `z i` under the copula mixture model
(as in `irreproducibleDiscoveryRate_posterior`). Then for every set `S` of findings, the
conditional expectation, given all the latent pairs `z`, of the fraction of irreproducible findings
in `S`, `#{i ∈ S | K i = 0} / #S`, is `IDR(S) = irreproducibleDiscoveryRate π₁ μ σ ρ z S`: for every
measurable weight `h` of the latent pairs,

`E[#{i ∈ S | K i = 0} / #S * h(z)] = E[IDR(S) * h(z)]`.
