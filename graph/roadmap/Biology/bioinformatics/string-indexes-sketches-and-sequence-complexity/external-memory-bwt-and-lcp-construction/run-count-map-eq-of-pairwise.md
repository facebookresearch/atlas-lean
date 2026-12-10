# Stuttering keys keep the runs of their images

Let `K` be a list sorted in nondecreasing
order and `K'` a list sorted in strictly increasing order, with the same elements. Then for every
map `g`, `runCount (K.map g) = runCount (K'.map g)`.

## Sources

- T. Gagie, G. Gourdel and G. Manzini, "Compressing and Indexing Aligned Readsets", arXiv:1809.07320v5 (2021), Section 3, proof of Theorem 1 (vertices with equal sort keys are adjacent and carry the same symbol).
