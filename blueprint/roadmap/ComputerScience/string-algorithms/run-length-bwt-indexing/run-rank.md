# Run Rank

Run-length rank on an encoding `E`: with `k` one less than the number of run starts below
`r` (`0` if there is none), `runRank E c r` is `headRank E c k` (the occurrences of `c` in the
first `k` runs) plus, when run `k` has letter `c`, the partial count `r - predRunStartOf E r`
inside run `k`, the run containing position `r - 1`.
