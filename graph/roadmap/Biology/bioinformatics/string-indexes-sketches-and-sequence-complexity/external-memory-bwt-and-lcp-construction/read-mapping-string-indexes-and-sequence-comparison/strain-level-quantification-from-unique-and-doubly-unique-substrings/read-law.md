# Law of one read

For a finite sample `s : ι → κ` with abundances `p`, the measure on read
coordinates `(i, j) : ι × ℕ` (sample genome `s i`, offset `j`) given by
`∑ i, ∑ j ∈ range (numLmers L (G (s i))), ENNReal.ofReal (p i / lmerMass L G s p) • dirac (i, j)`,
the weight `ENNReal.ofReal (p i / lmerMass L G s p)` on each coordinate `(i, j)` with
`j < numLmers L (G (s i))`; `ENNReal.ofReal` sends a negative weight to `0`.

## Sources

- K. Zhu et al., *Strain level microbial detection and quantification with applications to single cell metagenomics*, Nature Communications 13 (2022), 6430, Methods, Theorem 1 (reads sampled independently and uniformly at random from all positions on a genome `s_i` distributed according to the abundances).
