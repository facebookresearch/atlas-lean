# An unbridged triple repeat leaves the observed reads unchanged (Theorem 1)

Let the
sequence `s` carry a triple repeat `A` at the positions `t₁, t₂, t₃`, with `A` nonempty, the
three copies pairwise disjoint and inside `s`, and the letters following the first two copies
different; let the reads have any natural length `L` (no `2 ≤ L` premise is needed), start at the positions listed in `T`, and
each have its `L` letters inside `s`; and let none of the three copies be bridged by those
reads. Then some sequence `s'` differs from `s`, has the same length, and carries the same
reads: there are as many starting positions in `s'` as there are in `T`, each with its `L`
letters inside `s'`, at which the reads are exactly those observed in `s`, in the same order.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", subsection "Ukkonen's condition", Theorem 1, for a triple repeat whose copies are all unbridged.
