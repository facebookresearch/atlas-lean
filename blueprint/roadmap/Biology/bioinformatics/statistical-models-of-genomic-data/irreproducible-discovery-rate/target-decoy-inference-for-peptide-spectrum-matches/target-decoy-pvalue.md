# Target Decoy PValue

The empirical target–decoy p-value from the first `q` spectra, indexed
by `Finset.range q`. It counts decoy maxima at least as large as the target
maximum, adds one, and divides by `q + 1`. When `g < q`, the sum includes
the decoy from spectrum `g` itself.
