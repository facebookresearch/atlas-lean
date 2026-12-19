# Symbolic execution with separation logic

*Proof-theoretic symbolic execution with separation logic* represents abstract program states as disjunctions of symbolic heaps $\Pi \land \Sigma$ and executes primitive heap commands by *rearranging* the spatial part $\Sigma$ to expose the accessed memory cell, applying the small axiom locally, and leaving the untouched frame unmodified.

A symbolic state is a finite set of symbolic heaps $\exists \vec{x}.\, (\Pi \land \Sigma)$, where $\Pi$ is a conjunction of pure equalities and disequalities and $\Sigma$ is a separating conjunction of points-to cells $E \mapsto F$ and inductive shape predicates such as $\mathrm{ls}(E, F)$. Given a command accessing address $E$ (lookup $x := [E]$, mutation $[E] := F$, or disposal $\mathrm{dispose}(E)$), symbolic execution proceeds in two steps:

1. **Rearrangement (unfolding)**: if $E \mapsto -$ does not appear explicitly in $\Sigma$, unfold any inductive predicate whose head aliases $E$ (splitting into empty and non-empty cases via pure assumptions in $\Pi$); if no points-to cell for $E$ can be exposed, report a symbolic memory fault $\top_{\mathrm{fault}}$.
2. **Local update**: rewrite only the exposed cell $E \mapsto -$ according to the command's small axiom—substituting a fresh existential variable for old values—while carrying the remaining spatial frame $\Sigma'$ intact.

Procedure calls invoke a *frame-inference* procedure $\mathrm{Frame}(\Delta, P) = F$ checking $\Delta \models P \ast F$, replacing $P$ by the callee's postcondition $Q$ to obtain $Q \ast F$.

## Depends on

- [Symbolic heaps with list segments](../symbolic-heaps-and-bi-abduction/symbolic-heaps-with-list-segments.md)
- [Small axioms of separation logic](../separating-implication-and-small-axioms/small-axioms-of-separation-logic.md)

## Proof depends on

None.

## Sources

- J. Berdine, C. Calcagno and S. Ishtiaq, "SLAYER: Memory Safety for Systems-Level Code", *Proceedings of CAV 2011*, LNCS 6806, Springer, 2011, pp. 178–183, [DOI 10.1007/978-3-642-22110-1_15](https://doi.org/10.1007/978-3-642-22110-1_15), Sections 2–3.
- J. C. Reynolds, "Separation Logic: A Logic for Shared Mutable Data Structures", *Proceedings of LICS 2002*, IEEE, 2002, pp. 55–74, [DOI 10.1109/LICS.2002.1029817](https://doi.org/10.1109/LICS.2002.1029817), Section 3.
