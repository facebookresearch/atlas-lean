# Poisson counts on the genealogy

Given the steps `ω`, independent Poisson counts with means
`μ * (internalLength Λ n ω).toNNReal` and `μ * (externalLength Λ n ω).toNNReal`, where
`ENNReal.toNNReal` sends an infinite length to `0`. Where both lengths are finite, these are the
laws of the numbers of mutations on the internal and on the external branches when mutations fall
on the tree as a Poisson process of rate `μ` per unit branch length. An infinite length, as for
`Λ = 0` and `n ≥ 2`, gets mean `0` and so no mutation, whereas a Poisson process of positive rate
would put infinitely many mutations on it.
