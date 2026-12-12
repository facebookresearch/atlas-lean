# Three undecidable SPARQL filter fragments

Satisfiability is undecidable in each of the three fragments $\mathrm{SPARQL}(\neg\mathrm{bound})$, $\mathrm{SPARQL}(=,\ne)$ and $\mathrm{SPARQL}(=_c)$. In each case there is no algorithm deciding, for every input pattern with only the indicated filters, whether there is an RDF graph on which it returns at least one solution mapping.

## Proof sketch

For negated bound tests the endpoint encoding sends a Downward Algebra expression $e$ to a pattern $P_e$ that is satisfiable exactly when $e$ is. For variable comparisons the source reduces two-satisfiability; for constant equalities it reduces $ab$-satisfiability. Each is an undecidable source problem, and in the last two reductions a separate test on the endpoints enforces the witness restriction.

## Depends on

- [Finite RDF graphs](finite-rdf-graphs.md)
- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)
- [Satisfiability of a SPARQL pattern](satisfiability-of-a-sparql-pattern.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Finite satisfiability in the Downward Algebra is undecidable](undecidability-of-downward-algebra-satisfiability.md)
- [Encoding Downward Algebra expressions by SPARQL patterns](encoding-downward-algebra-in-sparql.md)
- [Two-satisfiability in the Downward Algebra is undecidable](undecidability-of-two-satisfiability.md)
- [Reducing two-satisfiability to SPARQL variable comparisons](two-satisfiability-reduction-by-variable-comparisons.md)
- [Satisfiability with two designated elements is undecidable](undecidability-of-designated-elements-satisfiability.md)
- [Reducing designated-element satisfiability to constant equalities](designated-elements-reduction-by-constant-equalities.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §4, Theorem 11, p. 412; §§4.2–4.4, pp. 415–417.
- The same three cases are Theorem 10 of [arXiv:1406.1404v2](https://arxiv.org/abs/1406.1404v2), §4.
