# SPARQL patterns

A pattern is satisfiable if it has a solution on some finite RDF graph. The two
maximal fragments with decidable satisfiability allow positive bound tests and
constant nonequalities. One also allows variable equalities, the other variable
nonequalities. The three minimal fragments contained in neither allow, respectively,
only negated bound tests, only comparisons between variables (both equality and
nonequality), or only constant equalities.

## Patterns and solutions

- [RDF graphs](rdf-graphs.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Set semantics of SPARQL patterns](pattern-semantics.md)
- [Satisfiability of a SPARQL pattern](pattern-satisfiability.md)

## Source problems

- [The one-symbol Downward Algebra](downward-algebra.md)
- [Finite satisfiability in the Downward Algebra](finite-satisfiability.md)
- [Active-domain restrictions on Downward Algebra satisfiability](active-domain-restrictions.md)

## Simulating difference

- [An active-domain pattern for RDF graphs](active-domain-pattern.md)
- [Removing compatible matches with a negated bound test](minus-negated-bound.md)
- [Removing compatible matches with variable comparisons](minus-variable-comparisons.md)
- [Removing compatible matches with constant equalities](minus-constant-equalities.md)

## Representing binary relations

- [The subject–object relation of an RDF graph](subject-object-relation.md)
- [Two-variable representation of a Downward Algebra expression](two-variable-representation.md)
- [Translation with negated bound tests](translation-negated-bound.md)
- [Translation with variable comparisons](translation-variable-comparisons.md)
- [Translation with constant equalities](translation-constant-equalities.md)
- [Testing for two distinct endpoints](two-endpoint-test.md)
- [Testing for two prescribed endpoints](prescribed-endpoint-test.md)

## Reductions and undecidability

- [Input codes for the Downward Algebra and SPARQL](input-codes.md)
- [Syntax operations](syntax-operations/README.md)
- [Numbering the auxiliary variables of a pattern](numbering-the-auxiliary-variables-of-a-pattern.md)
- [Reduction to SPARQL with negated bound tests](reduction-negated-bound.md)
- [Reduction to SPARQL with variable equalities and nonequalities](reduction-variable-comparisons.md)
- [Reduction to SPARQL with constant equalities](reduction-constant-equalities.md)
- [Undecidable fragments of SPARQL pattern satisfiability](undecidable-filter-fragments.md)

## Sources

- Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §1, p. 404, §3, p. 407, and §4, p. 412, opening paragraph and Theorem 11.
