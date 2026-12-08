# Affine-gap alignment scores are superadditive

For a substitution score $\sigma$, a
gap-open score $o$ and a gap-extend score $e$, which are added to the alignment score, with
$o \le e$ (so opening a gap is penalized at least as much as extending one), the optimal
affine-gap alignment score $G$ satisfies $G(u, u') + G(v, v') \le G(u v, u' v')$: concatenating
optimal alignments of the parts gives an alignment of the concatenations, and a gap run crossing
the junction pays one opening instead of two.

## Sources

- C. Zhong and S. Zhang, "Efficient alignment of RNA secondary structures using sparse dynamic programming", BMC Bioinformatics 14 (2013), article 269, doi:10.1186/1471-2105-14-269, section "Methods", subsection "Preliminaries and definitions" (affine gap penalties $g < e$ on loop regions).
