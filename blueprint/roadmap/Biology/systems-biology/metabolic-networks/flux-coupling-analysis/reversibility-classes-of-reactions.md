# Reversibility classes of reactions

Let $(S, \mathrm{Irr})$ be a metabolic network with steady-state flux cone $C$, and let $\mathrm{Rev} = \{1, \dots, n\} \setminus \mathrm{Irr}$ be its reversible reactions. A reversible reaction $i$ is **fully reversible** if some $v \in C$ has $v_i \ne 0$ and $v_k = 0$ for all $k \in \mathrm{Irr}$, and **pseudo-irreversible** otherwise. Define

- $\mathrm{Frev}$, the fully reversible reactions;
- $\mathrm{Prev}$, the pseudo-irreversible reactions $i$ with $v^+_i > 0 > v^-_i$ for some $v^+, v^- \in C$;
- $\mathrm{Irev}$, the reactions outside $\mathrm{Frev} \cup \mathrm{Prev}$ with $v_i \ne 0$ for some $v \in C$ (the unblocked irreversible reactions and the reversible ones whose flux has constant sign on $C$);
- $\mathrm{Blk}$, the blocked reactions.

## Expansion

Statement prerequisites:

- [Flux Cone](flux-cone.md)
- [Is Blocked](is-blocked.md)

## Sources

- A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, Definition 3, <https://doi.org/10.1186/1471-2105-13-57>, PMCID PMC3515416.
