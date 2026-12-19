# Footprint discovery and precondition inference

*Footprint discovery* (compositional precondition inference) computes Hoare-style summaries $\{M\}\, f(\vec{x})\, \{Q\}$ for procedures without user-supplied preconditions by threading an accumulated *anti-frame* $M$ alongside the current symbolic heap $\Delta$ during forward symbolic execution.

An abstract state of the footprint analyzer is a pair $(M, \Delta)$ of symbolic heaps whose meaning for the prefix $C$ executed so far is the valid specification $\{M\}\, C\, \{\Delta\}$. Execution of a procedure begins from $(\mathrm{emp}, \mathrm{emp})$. When the next atomic operation or callee requires precondition $P$ and the current post-state is $\Delta$:

1. invoke bi-abduction to compute $(M', F)$ satisfying $\Delta \ast M' \models P \ast F$;
2. conjoin the newly discovered missing resource $M'$ into the accumulated precondition, forming $(M \ast M',\, Q \ast F)$ (subject to satisfiability of $M \ast M'$ and variable-modification hygiene);
3. apply shape abstraction at loop headers to ensure termination of the fixed-point iteration.

Because each procedure is analyzed independently from $(\mathrm{emp}, \mathrm{emp})$ using only callee summaries, the resulting interprocedural analysis is *compositional* and scales linearly in the number of procedures once per-procedure summary sets are bounded.

## Depends on

- [Bi-abduction](../symbolic-heaps-and-bi-abduction/bi-abduction.md)
- [Symbolic execution with separation logic](symbolic-execution-with-separation-logic.md)

## Proof depends on

None.

## Sources

- J. Berdine, C. Calcagno and S. Ishtiaq, "SLAYER: Memory Safety for Systems-Level Code", *Proceedings of CAV 2011*, LNCS 6806, Springer, 2011, pp. 178–183, [DOI 10.1007/978-3-642-22110-1_15](https://doi.org/10.1007/978-3-642-22110-1_15), Sections 2 and 4.
- J. Brotherston, N. Gorogiannis and M. Kanovich, "Biabduction (and Related Problems) in Array Separation Logic", *Proceedings of CADE-26*, LNCS 10395, Springer, 2017, pp. 472–490, [DOI 10.1007/978-3-319-63046-5_29](https://doi.org/10.1007/978-3-319-63046-5_29), Section 1.
