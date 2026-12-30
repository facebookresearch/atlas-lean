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
- [Testing for two prescribed endpoints](prescribed-endpoint-test.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Expansion

Give a uniform procedure to construct a pattern $P_e$ in this fragment from
$e$, including variable renaming. Verify the [two-variable representation](two-variable-representation.md)
for its output: both variables must be bound in every solution on every graph
$G$, and their pairs of values must form exactly $e(J_G)$ whenever both $a$ and
$b$ occur as endpoints of the subject–object relation $J_G$.

Include the construction of $Q_e=P_e\ \mathrm{AND}\ T_e$, where $T_e$ tests
for the prescribed endpoints $a,b$ using six fresh variables. For the
[input encodings](input-codes.md), exhibit one multi-stack machine computing
a total function $F:\mathbb N\to\mathbb N$ on binary numerals with
$F(E_{\mathrm{DA}}(e))=E_{\mathrm{SPARQL}}(Q_e)$ for every $e$.

## Sources

- Pattern construction and satisfiability equivalence: Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.1, p. 415 (distinct constants), §4.2, Lemma 17 and its proof, p. 416, and §4.4, p. 417, adaptation of Lemma 17 and equivalence before Remark 18.
