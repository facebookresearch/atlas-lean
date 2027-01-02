# Undecidable fragments of SPARQL pattern satisfiability

Consider patterns built from triples using AND, UNION, OPT and FILTER, with set
semantics on finite RDF graphs. For each of the following choices of allowed
filter classes, no algorithm decides whether an input pattern has a solution on
some such graph:

- $\mathrm{SPARQL}(\neg\mathrm{bound})$: tests that a variable is unbound;
- $\mathrm{SPARQL}(=,\ne)$: equalities and nonequalities between variables;
- $\mathrm{SPARQL}(=_c)$: equalities between a variable and a constant.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [Satisfiability of a SPARQL pattern](pattern-satisfiability.md)
- [Input codes for the Downward Algebra and SPARQL](input-codes.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Decoding expressions and patterns](syntax-operations/decoding.md)
- [Reduction to SPARQL with negated bound tests](reduction-negated-bound.md)
- [Reduction to SPARQL with variable equalities and nonequalities](reduction-variable-comparisons.md)
- [Reduction to SPARQL with constant equalities](reduction-constant-equalities.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Find a settling proof of undecidability for [finite satisfiability](finite-satisfiability.md)
in the one-symbol Downward Algebra. Link that result and the corresponding
undecidability results for [two-satisfiability and $ab$-satisfiability](active-domain-restrictions.md)
as proof prerequisites.

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4, Theorem 11, p. 412, and §§4.1–4.4, pp. 413–417. Theorem 13 on p. 413 cites a preprint for the source problem (bibliography, p. 428).
