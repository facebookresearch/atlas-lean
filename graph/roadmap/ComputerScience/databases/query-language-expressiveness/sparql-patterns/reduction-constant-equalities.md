# Reduction to SPARQL with constant equalities

Fix distinct IRIs $a,b$ in the SPARQL vocabulary. The goal is a single computable
map taking each one-symbol Downward Algebra expression $e$ to a pattern $Q_e$ in
$\mathrm{SPARQL}(=_c)$. For every $e$, $Q_e$ must be satisfiable if and only if
$e$ is $ab$-satisfiable. Both prescribed IRIs must occur among the endpoints of
the finite witness relation for $e$.

## Depends on

- [RDF graphs](rdf-graphs.md)
- [Active-domain restrictions on Downward Algebra satisfiability](active-domain-restrictions.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Satisfiability of a SPARQL pattern](pattern-satisfiability.md)
- [Input codes for the Downward Algebra and SPARQL](input-codes.md)

## Proof depends on

- [Decoding expressions and patterns](syntax-operations/decoding.md)
- [Syntax constructors and case analysis](syntax-operations/constructors-and-cases.md)
- [Fresh variables for SPARQL patterns](syntax-operations/fresh-variables.md)
- [Renaming SPARQL variables](syntax-operations/variable-renaming.md)
- [Translation with constant equalities](translation-constant-equalities.md)
- [Two-variable representation of a Downward Algebra expression](two-variable-representation.md)
- [Removing compatible matches with constant equalities](minus-constant-equalities.md)
- [Testing for two prescribed endpoints](prescribed-endpoint-test.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Sources

- Pattern construction and satisfiability equivalence: Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, p. 415 (distinct constants), §4.2, Lemma 17 and its proof, p. 416, and §4.4, p. 417, adaptation of Lemma 17 and equivalence before Remark 18.
