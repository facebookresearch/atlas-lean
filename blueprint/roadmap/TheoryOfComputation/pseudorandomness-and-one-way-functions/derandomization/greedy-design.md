# Greedy Design

Enumerate all subset masks in increasing order, accepting each block of
size `n` whose intersection with every accepted block has size at most `a`.
Return the first `Nat.nthRoot 10 (2 ^ a)` accepted blocks.
