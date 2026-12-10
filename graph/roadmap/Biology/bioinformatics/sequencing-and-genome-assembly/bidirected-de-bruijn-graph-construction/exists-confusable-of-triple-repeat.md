# A sequence with a triple repeat has a confusable partner

Let the sequence `s` carry a
triple repeat `A` at `t₁, t₂, t₃` with pairwise disjoint copies, let the letters following the
first two copies differ (`rightChar s A t₁ ≠ rightChar s A t₂`), and let the read length `L`
satisfy `2 ≤ L` and `L ≤ |A| + 1`, so that no read reaches across a copy. Then some sequence `s'`
differs from `s`, has the same length, and has `kmers L s'` a permutation of `kmers L s`: the
same reads of length `L` at all starting positions, with the same multiplicities.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Theorem 1 and the paragraph introducing triple repeats, where three unbridged copies of a triple repeat allow the exchange analogous to that of Figure 4.
