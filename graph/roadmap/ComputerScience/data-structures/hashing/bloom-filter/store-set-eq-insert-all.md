# A stored set is inserted element by element

For every list `l` whose elements are exactly
those of a finite set `S`, each once, in any order, the Bloom filter with hash functions `hashes`
that stores `S` is the empty filter with the same hash functions after inserting the elements of
`l` one after another.
