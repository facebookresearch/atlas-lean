# Membership query of a stored set

The Bloom filter with hash functions `hashes` that
stores `S` accepts `y` if and only if, for every hash function `h`, some element `x ∈ S` and some
hash function `h'` satisfy `h' x = h y`.
