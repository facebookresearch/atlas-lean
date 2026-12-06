# Additional-prefix q-gram filtering

Candidate generation for all-mapper read alignment with an inverted index of genome q-grams. The pigeonhole principle over non-overlapping q-grams of a read gives the classical $k+1$ prefix filter; taking one extra non-overlapping q-gram strengthens it to a "two of $k+2$" filter that returns fewer candidate locations without losing any true mapping.

- [Two-of-(k+2) non-overlapping q-gram filter](two-of-k-plus-2-non-overlapping-q-gram-filter.md)
- [Maximal exact matches](maximal-exact-matches/README.md)
- [Block pigeonhole filters for edit-distance search](block-pigeonhole-filters-for-edit-distance-search/README.md)
- [Maximal exact match seeding](maximal-exact-match-seeding/README.md)
- [Distinct maximal unique matches start at distinct query positions](eq-and-eq-of-is-maximal-match.md)
- [At most $m$ maximal unique matches](encard-is-maximal-match-le.md)
- [Quadratically many maximal exact matches](encard-is-maximal-match-flatten-replicat.md)
- [Maximal exact matches from the suffix array of the reference](is-maximal-match-nil-iff-suffix-array.md)
- [Uniqueness of a maximal match read off suffix-array intervals](is-maximal-match-iff-sa-search.md)
- [Pattern over a block partition](pattern.md)
- [A pattern matching a string with offsets](matches.md)
- [Gap openings of an alignment](gap-openings.md)
- [Affine gap cost of an alignment](affine-cost.md)
- [Canonical match of two strings](is-canonical-match.md)
- [Canonicity check of a match](canonical-check.md)
- [Block-chain lemma for edit-distance neighbours](block-chain-lemma.md)
