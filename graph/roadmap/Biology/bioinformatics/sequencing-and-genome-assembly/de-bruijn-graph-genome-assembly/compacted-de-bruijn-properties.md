# Compacted de Bruijn graph: unitigs partition the `k`-mers up to rotation, walks are kept

Let `K` be a finite set of words of length `k` (`1 ≤ k`) over a linearly ordered alphabet, with de
Bruijn graph `deBruijnAdj K`, unitigs `IsUnitig K` and compacted graph `compactedVertices K`,
`compactedAdj K`.

* The unitigs are the maximal non-branching paths: the non-branching paths that are an infix of no
  other non-branching path. A unitig `p` of `ℓ` `k`-mers spells a string `spell p` of `k + ℓ - 1`
  letters whose `k`-mers (`kmers k`) are `p`.
* The unitigs partition `K` up to rotation: every element of `K` lies on exactly one vertex of the
  compacted graph; every unitig is a rotation of a vertex of the compacted graph, and differs from
  it only if it is circular (its last `k`-mer is joined to its first by an edge, with out-degree
  `1` and in-degree `1`); two unitigs that share a `k`-mer are rotations of one another; the
  `k`-mers of a circular unitig all have in- and out-degree `1`; and every cycle of pairwise
  distinct elements of `K` of in- and out-degree `1`, each joined by an edge to the next and the
  last to the first, is a circular unitig.
* Compaction keeps the walks: for a walk `Ps` of the compacted graph and offsets `a`, `b` (`a`
  less than the length of its first vertex, `b` less than that of its last, and `a + b` less than
  the length of the vertex when the walk has only one), the list of the `k`-mers of its vertices
  with `a` of them dropped at the front and `b` at the back (`reading Ps a b`) is a walk of the de
  Bruijn graph (a nonempty list of elements of `K`, each joined by an edge to the next), and every
  walk of the de Bruijn graph is obtained so from exactly one such walk with offsets. Hence the
  strings spelled by walks of the de Bruijn graph are those spelled by walks of the compacted graph
  read at `k`-mer resolution; they are the strings of at least `k` letters whose `k`-mers all lie
  in `K`; and a walk `W` of the de Bruijn graph is the list of `k`-mers of its string `spell W`.
* The compacted graph has at most as many vertices as the de Bruijn graph.

## Sources

- R. Chikhi, A. Limasset and P. Medvedev, *Compacting de Bruijn graphs from sequencing data quickly and in low memory*, Bioinformatics 32(12) (2016) i201–i208, Section 3 (the de Bruijn graph of a set of `k`-mers, unitigs and maximal unitigs) and Section 5, Lemma 2 (the maximal unitigs partition `K`, there for inputs without circular unitigs).
