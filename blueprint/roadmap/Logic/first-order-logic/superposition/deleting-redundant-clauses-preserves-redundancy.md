# Deleting redundant clauses preserves redundancy

Let $N$ and $D$ be clause sets. If every member of $D$ is redundant with respect to $N$, then every clause redundant with respect to $N$ is redundant with respect to $N\setminus D$. The hypothesis concerns the removed clauses themselves.

## Depends on

- [Redundancy via strictly smaller ground instances](redundancy-of-a-superposition-clause.md)

## Proof depends on

- [Well-founded ground clause ordering from two multiset extensions](../term-rewriting/termination/the-multiset-extension-preserves-well-foundedness.md)
- [Well-founded induction](../../../Order/ordered-sets/well-founded-induction.md)

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.4, Lemma 3.13, p. 60. The notes refer the proof to the first course. The argument here spells out the induction.
