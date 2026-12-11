# Bisulfite-aware de Bruijn hashing

## de Bruijn hash functions and the hash of a text

- [A de Bruijn hash maps de Bruijn edges to de Bruijn edges](is-de-bruijn-hash-iff-kmer-edge.md)
- [The windows of the hash of a text](kmers-text-hash.md)
- [Length of the hash of a text](length-text-hash.md)
- [The hash of a text is well defined](exists-unique-text-hash.md)
- [Pattern matching through hashes](match-at-text-hash.md)

## The bisulfite hash

- [The bisulfite hash has `w` bits](length-bs-hash.md)
- [The bisulfite hash is invariant under bisulfite conversions](bs-hash-eq-of-bisulfite.md)
- [The bisulfite hash is a de Bruijn hash function](is-de-bruijn-hash-bs-hash.md)

## Mismatches

- [Mismatches move the bisulfite hash by at most twice as many bits](within-mismatches-bs-hash.md)
- [A `k`-mismatch search only visits the radius-`2 k` ball](bs-hash-mem-hamming-ball.md)
- [The bisulfite hash is Hamming-aware](is-hamming-aware-bs-hash.md)
- [The bisulfite hash has false positives](exists-not-match-at-bs-hash.md)
