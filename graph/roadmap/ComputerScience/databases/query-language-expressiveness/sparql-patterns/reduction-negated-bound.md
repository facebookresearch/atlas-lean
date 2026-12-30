# Reduction to SPARQL with negated bound tests

The goal is a single computable map taking each one-symbol Downward Algebra
expression $e$ to a pattern $P_e$ in $\mathrm{SPARQL}(\neg\mathrm{bound})$.
For every $e$, $P_e$ must be satisfiable if and only if $e$ is finitely
satisfiable, with no active-domain restriction on the witness relation.

## Depends on

- [Finite satisfiability in the Downward Algebra](finite-satisfiability.md)
- [SPARQL patterns and filter fragments](pattern-syntax.md)
- [Satisfiability of a SPARQL pattern](pattern-satisfiability.md)
- [Input codes for the Downward Algebra and SPARQL](input-codes.md)

## Proof depends on

- [Decoding expressions and patterns](syntax-operations/decoding.md)
- [Syntax constructors and case analysis](syntax-operations/constructors-and-cases.md)
- [Fresh variables for SPARQL patterns](syntax-operations/fresh-variables.md)
- [Renaming SPARQL variables](syntax-operations/variable-renaming.md)
- [Translation with negated bound tests](translation-negated-bound.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Expansion

Give a uniform procedure to construct $P_e$ from $e$, including renaming and
choosing fresh variables. Verify that its output satisfies both clauses of the
[two-variable representation](two-variable-representation.md) on every RDF graph.

For the [input encodings](input-codes.md), exhibit one multi-stack machine
computing a total function $F:\mathbb N\to\mathbb N$ on binary numerals with
$F(E_{\mathrm{DA}}(e))=E_{\mathrm{SPARQL}}(P_e)$ for every $e$.

## Sources

- Pattern construction and satisfiability equivalence: Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.2, pp. 415–416, Lemma 17, its proof and the reduction following it.
