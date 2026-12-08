# Hashing Graph

The hashing graph of keys `X` and slots `Y` under hash functions `h`: its vertices are disjoint
copies of the keys `X` and the slots `Y`; a key `x` is adjacent to a slot `y` exactly when some
hash sends `x` to `y`; and there are no edges between two keys or between two slots. Repeated
hash choices give a single edge.
