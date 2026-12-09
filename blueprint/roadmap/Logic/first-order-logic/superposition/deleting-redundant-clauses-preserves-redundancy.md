# Deleting redundant clauses preserves redundancy

Let $N$ and $D$ be clause sets. If every member of $D$ is redundant with respect to $N$, then every clause redundant with respect to $N$ is redundant with respect to $N\setminus D$. The hypothesis concerns the removed clauses themselves; it is not enough that their removal preserve satisfiability of $N$.

## Proof sketch

Induct on a ground instance $B$ in $G_\Sigma(N)$. It follows from surviving instances no larger than $B$: if it is already an instance of a surviving clause, use $B$ itself. Otherwise it comes from a removed clause, so it follows from instances strictly smaller than $B$. Apply induction to each of these smaller instances and use transitivity of semantic consequence. Now take a ground instance of any clause redundant with respect to $N$. Its original justification uses only strictly smaller instances; replacing those justifications as above still uses only survivors strictly below the original instance. This holds for every ground instance, as required.

## Depends on

- [Redundancy via strictly smaller ground instances](redundancy-of-a-superposition-clause.md)

## Proof depends on

- [Well-founded ground clause ordering from two multiset extensions](../term-rewriting/termination/the-multiset-extension-preserves-well-foundedness.md)
- [Well-founded induction](../../../Order/ordered-sets/well-founded-induction.md)

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.4, Lemma 3.13, p. 60. The notes refer the proof to the first course. The argument here spells out the induction.
