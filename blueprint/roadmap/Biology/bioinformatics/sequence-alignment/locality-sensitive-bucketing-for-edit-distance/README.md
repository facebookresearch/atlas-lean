# Locality-sensitive bucketing for edit distance

A locality-sensitive bucketing (LSB) function sends each length-$n$ sequence to a set of buckets so that sequences within edit distance $d_1$ always share a bucket and sequences at edit distance at least $d_2$ never do. It generalizes deterministic locality-sensitive hashing by allowing several buckets per sequence, which makes exact (gap-free or small-gap) separation possible for seed-and-compare pipelines on biological sequences.

- [Packing lower bound for sensitive bucketing](packing-lower-bound-for-sensitive-bucketing.md)
- [Tight bounds for (1, 2)-sensitive bucketing](tight-bounds-for-1-2-sensitive-bucketing.md)
- [Computing (1, 2)-sensitive buckets in linear time](computing-1-2-sensitive-buckets-in-linear-time.md)
- [Guaranteed subsets and gapped bucketing functions](guaranteed-subsets-and-gapped-bucketing-functions.md)
- [Order min hash for edit distance](order-min-hash-for-edit-distance/README.md)
- [Min-hash read mapping](min-hash-read-mapping/README.md)
- [Is Sensitive](is-sensitive.md)
- [Stars](stars.md)
