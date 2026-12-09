# Finite determinacy is strictly weaker than unrestricted determinacy for conjunctive queries

**Finite determinacy is strictly weaker than unrestricted determinacy for conjunctive
queries.** There are a schema `S`, a finite set `Qs` of conjunctive queries with constants
admissible over `S`, and a conjunctive query `Q0` admissible over `S` such that `Qs`
finitely determines `Q0` but does not determine it:
`∃ S Qs Q0, FinitelyDetermines S Qs Q0 ∧ ¬ Determines S Qs Q0`.

## Sources

- T. Gogacz and J. Marcinkowski, "Red Spider Meets a Rainworm: Conjunctive Query Finite Determinacy Is Undecidable", PODS 2016, pp. 121–134, https://doi.org/10.1145/2902251.2902288; Section VII, "A separating example", of arXiv:1512.01681v1, https://arxiv.org/abs/1512.01681v1, whose views and query are the witness.
