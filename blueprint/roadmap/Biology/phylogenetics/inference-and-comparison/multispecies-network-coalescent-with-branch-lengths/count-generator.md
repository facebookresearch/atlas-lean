# Count Generator

The birth–hybridization generator on lineage counts: rate `k * birthRate` from `k` to `k + 1`,
rate `choose k 2 * ν` from `k` to `k - 1`, diagonal holding rate `-totalRate birthRate ν k`, and
zero otherwise.
