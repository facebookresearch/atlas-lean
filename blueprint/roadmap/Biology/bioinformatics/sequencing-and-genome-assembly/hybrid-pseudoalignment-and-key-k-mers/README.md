# Hybrid pseudoalignment and key k-mers

## The colored de Bruijn graph

- [Nodes of the de Bruijn graph of a colored database](nodes.md)
- [Color set of a `k`-mer](color-set.md)
- [First `k`-mer of a sequence of the database](is-first-kmer.md)
- [Last `k`-mer of a sequence of the database](is-last-kmer.md)
- [Key `k`-mer](is-key-kmer.md)
- [Set of key `k`-mers](key-kmers.md)
- [Forward walk to a key `k`-mer](is-walk-to-key.md)

## Pseudoalignment rules

- [`k`-mers of a query found in the database](found-kmers.md)
- [Hit count of a reference](hit-count.md)
- [Presence rule](presence-at-least.md)
- [Threshold method](threshold-reports.md)
- [Intersection method](intersection-reports.md)
- [Hybrid method](hybrid-reports.md)

## References with their reverse complements

- [Colored database of references with reverse complements](reference-database.md)

## Basic facts

- [Nodes are the `k`-mers of the database](mem-nodes.md)
- [Key `k`-mers are nodes](mem-nodes-2.md)
- [Membership in the set of key `k`-mers](mem-key-kmers.md)
- [A node that is not a key `k`-mer has out-degree one](out-deg-eq-one-of-not-is-key-kmer.md)

## Lemma 1

- [Membership in a color set](mem-color-set.md)
- [Nonempty color sets are those of nodes](color-set-nonempty-iff.md)
- [A node that is not a key `k`-mer has one out-neighbour, of the same color set](exists-unique-adj-and-color-set-eq.md)

## Forward walks to key `k`-mers

- [Forward walks to key `k`-mers exist](exists-is-walk-to-key.md)
- [The forward walk to a key `k`-mer is unique](eq-of-head-eq.md)
- [Color sets are constant along a forward walk to a key `k`-mer](color-set-eq.md)
- [Only key `k`-mers need explicit color sets](exists-mem-key-kmers-color-set-eq.md)
- [The distinct color sets are those of the key `k`-mers](image-color-set-key-kmers.md)

## Pseudoalignment rules

- [The threshold and hybrid methods agree when every `k`-mer of the query is indexed](threshold-reports-iff-hybrid-reports.md)
- [Hit counts over `K(Q)`](hit-count-found-kmers.md)
- [The hybrid method with `τ = 1` is the intersection method](hybrid-reports-one-iff.md)
- [The reported set of the intersection method](set-of-intersection-reports.md)
- [The hybrid method reports every reference the threshold method reports](of-threshold-reports.md)

## Reverse complements in the database

- [Color sets with reverse complements](mem-color-set-reference-database.md)
