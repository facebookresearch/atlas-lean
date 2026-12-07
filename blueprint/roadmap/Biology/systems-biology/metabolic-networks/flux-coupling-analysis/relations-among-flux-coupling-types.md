# Relations among the flux coupling types

For unblocked reactions $i, j, k$ of a metabolic network $(S, \mathrm{Irr})$:

- full coupling implies partial coupling: $i \backsim j \Rightarrow i \xleftrightarrow{=0} j$;
- partial coupling is the conjunction of the two directional couplings: $i \xleftrightarrow{=0} j \iff (i \xrightarrow{=0} j \text{ and } j \xrightarrow{=0} i)$;
- directional coupling is transitive: $i \xrightarrow{=0} j$ and $j \xrightarrow{=0} k$ imply $i \xrightarrow{=0} k$.

## Depends on

- [Directional Coupling](directional-coupling.md)
- [Partial Coupling](partial-coupling.md)
- [Fully Coupled](fully-coupled.md)

## Expansion

If $v_j = \lambda v_i$ with $\lambda \ne 0$ for all $v \in C$, then $v_i = 0$ exactly when $v_j = 0$. The second clause unfolds the definitions, and the third composes the two implications $v_i = 0 \Rightarrow v_j = 0 \Rightarrow v_k = 0$.

## Sources

- A. Larhlimi, L. David, J. Selbig and A. Bockmayr, "F2C2: a fast tool for the computation of flux coupling in genome-scale metabolic networks", BMC Bioinformatics 13 (2012) 57, Definition 2 and the remarks after it; transitivity of directional coupling: the remark after Observation 5 and Table 2, <https://doi.org/10.1186/1471-2105-13-57>, PMCID PMC3515416.
