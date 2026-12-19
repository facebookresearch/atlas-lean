# SPARQL patterns

Syntax and set semantics of SPARQL graph patterns over RDF graphs, and static analysis problems such as satisfiability.

For the six basic filter classes, Zhang, Van den Bussche and Picalausa identify two maximal decidable fragments: $\mathrm{SPARQL}(\mathrm{bound},=,\ne_c)$ and $\mathrm{SPARQL}(\mathrm{bound},\ne,\ne_c)$. The three minimal fragments not contained in either are precisely the [three undecidable cases of the theorem](three-undecidable-sparql-filter-fragments.md).

## Patterns and satisfiability

- [Finite RDF graphs](finite-rdf-graphs.md)
- [SPARQL patterns and their filter fragments](sparql-filter-fragments.md)
- [Set semantics of SPARQL patterns](set-semantics-of-sparql-patterns.md)
- [Satisfiability of a SPARQL pattern](satisfiability-of-a-sparql-pattern.md)

## Source problems for the reductions

- [Finite satisfiability in the Downward Algebra](finite-satisfiability-in-the-downward-algebra.md)
- [Active domain of a binary relation](active-domain-of-a-binary-relation.md)
- [Two-satisfiability in the Downward Algebra](two-satisfiability-in-the-downward-algebra.md)
- [Downward Algebra satisfiability with two designated elements](designated-elements-satisfiability-in-the-downward-algebra.md)
- [Isomorphism invariance of Downward Algebra nonemptiness](isomorphism-invariance-of-downward-algebra-nonemptiness.md)
- [Finite satisfiability in the Downward Algebra is undecidable](undecidability-of-downward-algebra-satisfiability.md)
- [Two-satisfiability in the Downward Algebra is undecidable](undecidability-of-two-satisfiability.md)
- [Satisfiability with two designated elements is undecidable](undecidability-of-designated-elements-satisfiability.md)

## Expressing difference

- [Difference by incompatibility of SPARQL solution mappings](incompatibility-difference-of-sparql-patterns.md)
- [Projection of SPARQL solutions](projection-of-sparql-solutions.md)
- [The cyclic triple pattern for the RDF active domain](rdf-active-domain-and-cyclic-triple-pattern.md)
- [A SPARQL pattern for the active domain of an RDF graph](active-domain-pattern.md)
- [Expressing difference with a negated bound test](minus-by-negated-bound.md)
- [Expressing difference with variable comparisons](minus-by-variable-comparisons.md)
- [Expressing difference with constant equalities](minus-by-constant-equalities.md)

## The reductions and the theorem

- [Encoding Downward Algebra expressions by SPARQL patterns](encoding-downward-algebra-in-sparql.md)
- [Reducing two-satisfiability to SPARQL variable comparisons](two-satisfiability-reduction-by-variable-comparisons.md)
- [Reducing designated-element satisfiability to constant equalities](designated-elements-reduction-by-constant-equalities.md)
- [Three undecidable SPARQL filter fragments](three-undecidable-sparql-filter-fragments.md)

## The fixed-predicate proof

The published encoding ignores the predicate column. In the earlier version of the proof the authors instead fix an IRI $r$ and represent the input relation $J$ by the triples $(c,r,d)$ for $(c,d)\in J$. The base pattern is $(?x,r,?y)$; union uses UNION, and composition uses AND after identifying a fresh middle variable and renaming the other auxiliary variables apart. For difference the earlier version uses

$$
\bigl(P_{e_1}\ \mathrm{OPT}\ (P_{e_2}\ \mathrm{AND}\ (?u,r,?w))\bigr)\ \mathrm{FILTER}\ \neg\mathrm{bound}(?u),
$$

with $?u,?w$ fresh and only the endpoints shared between operands. On the representing graph the endpoint pairs are exactly $e(J)$. Conversely, on an arbitrary witness graph the translated pattern ignores triples whose predicate is not $r$. These two properties give both directions of the satisfiability reduction. The variable-comparison variant uses incompatible inner nonequality and outer equality tests; the constant variant uses incompatible equalities to distinct constants.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [“On the Satisfiability Problem for SPARQL Patterns”](https://doi.org/10.1613/jair.5028), *Journal of Artificial Intelligence Research* **56** (2016), 403–428, §§1, 3–4.
- Zhang, Van den Bussche and Picalausa, [arXiv:1406.1404v2](https://arxiv.org/abs/1406.1404v2), §4.1, Lemma 13 and the reduction immediately following it. For the two adapted differences see §§4.2–4.3 of that version.
