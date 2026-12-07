# Murray–Williams: NP-hardness of MCSP implies EXP ≠ NP ∩ P/poly and EXP ≠ ZPP

If MCSP (truth table and binary threshold) is NP-hard under polynomial-time many-one reductions, then $\mathrm{EXP} \ne \mathrm{NP} \cap \mathrm{P/poly}$ and $\mathrm{EXP} \ne \mathrm{ZPP}$. In fact, if MCSP is NP-hard and $\mathrm{EXP} \subseteq \mathrm{P/poly}$, then $\mathrm{EXP} = \mathrm{NEXP}$.

## Proof sketch

A polynomial-time reduction from a sparse NEXP-complete padded language to MCSP produces truth tables that are themselves computable in exponential time, hence, if $\mathrm{EXP} \subseteq \mathrm{P/poly}$, of small circuit complexity; a short circuit for the reduction's output lets an exponential-time algorithm search all small circuits instead of all witnesses, putting NEXP in EXP. Combined with the nondeterministic time hierarchy and Karp–Lipton-style collapses this yields the separations.

## Depends on

- [The Minimum Circuit Size Problem MCSP and Gap-MCSP](minimum-circuit-size-problem.md)
- [The class EXP](../../time-and-space-classes/time-and-space-complexity-classes/part-02/exp.md)
- [The complexity class NEXP](../../time-and-space-classes/time-and-space-complexity-classes/part-04/nexp.md)
- [Polynomial time with polynomial advice](../../time-and-space-classes/time-and-space-complexity-classes/part-05/ppoly.md)
- [ZPP](../../time-and-space-classes/time-and-space-complexity-classes/part-07/zpp.md)
- [The complexity class NP](../../time-and-space-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

- [Nondeterministic time hierarchy](../../hierarchy-theorems-and-barriers/time-hierarchy-theorem/nondet-time-hierarchy.md)

## Sources

- C. D. Murray and R. R. Williams, "On the (Non) NP-Hardness of Computing Circuit Complexity", Theory of Computing 13, 2017.
