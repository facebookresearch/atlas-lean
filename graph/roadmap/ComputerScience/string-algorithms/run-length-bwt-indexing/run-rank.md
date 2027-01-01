# Run Rank

Run-length rank on an encoding `E`: with `k` one less than the number of run starts strictly
below `r` (`0` if there is none), `runRank E c r` is `headRank E c k` plus
`r - predRunStartOf E r` when `(E.getD k (⊥, 0)).1 = c`, and plus `0` otherwise. At `r = 0` it
is zero. When `E = runEncode L` and `0 < r ≤ L.length`, pair `k` is the run containing
zero-based position `r - 1`.
