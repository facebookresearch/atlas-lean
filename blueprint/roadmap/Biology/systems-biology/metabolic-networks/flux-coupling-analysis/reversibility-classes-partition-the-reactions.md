# The reversibility classes partition the reactions

For a metabolic network $(S, \mathrm{Irr})$ with $n$ reactions, the sets $\mathrm{Frev}$, $\mathrm{Prev}$, $\mathrm{Irev}$ and $\mathrm{Blk}$ are pairwise disjoint and $\mathrm{Blk} \cup \mathrm{Irev} \cup \mathrm{Prev} \cup \mathrm{Frev} = \{1, \dots, n\}$.

## Depends on

- [Reversibility classes of reactions](reversibility-classes-of-reactions.md)

## Expansion

A fully reversible reaction has a flux with $v_i \ne 0$, so it is unblocked, and $\mathrm{Prev}$ consists of pseudo-irreversible reactions, so $\mathrm{Frev} \cap \mathrm{Prev} = \emptyset$; $\mathrm{Irev}$ excludes both by definition and consists of unblocked reactions, and every reaction outside $\mathrm{Frev} \cup \mathrm{Prev}$ is either blocked or carries a nonzero flux.

## Sources

- A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, Definition 3 and the note after it, <https://doi.org/10.1186/1471-2105-13-57>, PMCID PMC3515416.
