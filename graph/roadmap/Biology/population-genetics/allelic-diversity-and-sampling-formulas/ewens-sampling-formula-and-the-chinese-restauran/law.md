# Law

The **Ewens–Pitman urn** with parameters `0 ≤ α < 1` and `θ > -α`: the law of its path
`x = (x n)_{n ∈ ℕ}` of allelic partitions, `x n` a partition of `n`, started from the empty
partition of `0` and moved by `stepKernel` at every step (`Kernel.trajMeasure`). Along a path
`x` we write `K_n = (x n).parts.card` and `K_{r,n} = (x n).parts.count r`.
