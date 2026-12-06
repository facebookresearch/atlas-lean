# Greedy design

Run through the masks `k = 0, 1, …, 2 ^ ℓ - 1` in increasing order with a
list of accepted blocks, initially empty, and append the block of `k` when it has exactly `n`
elements and meets every block accepted so far in at most `a` elements. The result is the list
of the first `Nat.nthRoot 10 (2 ^ a)` accepted blocks, that is `⌊(2 ^ a) ^ (1 / 10)⌋` of them,
in acceptance order, or of all accepted blocks when there are fewer. The function is total: for
example, no block is accepted when `n > ℓ`, and the result is then empty.
