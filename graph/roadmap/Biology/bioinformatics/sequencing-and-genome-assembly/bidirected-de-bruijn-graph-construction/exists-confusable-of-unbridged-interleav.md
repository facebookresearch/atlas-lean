# Unbridged interleaved repeats leave the observed reads unchanged (Theorem 1)

Let the
sequence `s` carry an interleaved pair of maximal repeats `A` at the positions `t₁, t₃` and `B`
at the positions `t₂, t₄`, with both factors nonempty and the four copies pairwise disjoint and
inside `s`; let the reads have length `L` with `2 ≤ L`, start at the positions listed in `T`,
and each have its `L` letters inside `s`; and let none of the four copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Theorem 1, for a pair of interleaved repeats whose copies are all unbridged.
