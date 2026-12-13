# Run Start Samples

With `SA = suffixArray (withSentinel t)`, the samples `{SA[j] - 1 : j ∈ rows, 0 < SA[j]}`:
the positions immediately before the positive suffix-array entries in the given rows. A row
outside the suffix array reads as `0` and contributes no sample.
