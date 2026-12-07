# Positive power at a position, with a binary countdown

For `k < |w|`: convert the index
to a counter, remove the entry, run the exact subset-sum procedure with target `q - 1`, then one
counted addition and one counted comparison. Its answer is that of `positivePowerAt`, which
decides positive power for `q > 0`.
