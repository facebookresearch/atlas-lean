# Saturation up to redundancy for superposition

Fix the ordered superposition inference relation. A set $N$ of universally closed equality clauses is **saturated up to redundancy** if, for every permitted inference whose premises all lie in $N\setminus\mathrm{Red}(N)$, its conclusion belongs to $N\cup\mathrm{Red}(N)$. Both memberships use the same representation of clauses as the inference relation. Saturation is a property of a single set of clauses, not a scheduling condition on a run.

## Depends on

- [The ordered inference relation](superposition-calculus.md)
- [Redundancy of a clause](redundancy-of-a-superposition-clause.md)

## Proof depends on

None. This page defines the object or relation above.

## Sources

- U. Waldmann, [*Automated Reasoning II*](https://rg1-teaching.mpi-inf.mpg.de/autrea2-ss24/notes-current.pdf), summer term 2024, §3.3, p. 53, the definition following $\mathrm{Red}(N)$. See §3.4, pp. 60–61, for the distinct run and fairness conditions.
