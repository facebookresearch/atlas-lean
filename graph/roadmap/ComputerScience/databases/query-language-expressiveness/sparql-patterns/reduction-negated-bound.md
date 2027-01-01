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
- [Two-variable representation](two-variable-representation.md)
- [The subject–object relation of an RDF graph](subject-object-relation.md)
- [RDF graphs](rdf-graphs.md)

## Proof depends on

- [Numbering the auxiliary variables of a pattern](numbering-the-auxiliary-variables-of-a-pattern.md)
- [Decoding expressions and patterns](syntax-operations/decoding.md)
- [Syntax constructors and case analysis](syntax-operations/constructors-and-cases.md)
- [Fresh variables for SPARQL patterns](syntax-operations/fresh-variables.md)
- [Renaming SPARQL variables](syntax-operations/variable-renaming.md)
- [Translation with negated bound tests](translation-negated-bound.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Expansion

Use the [input codes](input-codes.md) with $N(j,d)=1+\pi(j,d)$. Return zero
if the Downward Algebra decoder fails. Otherwise start the numbered
translation with output indices $0,1$ and counter $2$. Reserve $k$ names
at counter $c$ by applying fresh selection to the empty pattern list and
the singleton index list $[c-1]$. The resulting block starts at $c$.
This assigns final names directly, so the renaming list is empty.

Write $B_j(P,Q)=N(j,\pi(P,Q))$ for a binary pattern constructor on codes
and $T(x,y,z)=N(0,\pi(3x,\pi(3y,3z)))$ for an all-variable triple.
For a leaf return $T(x,p,y)$ with the reserved predicate index $p$.
Combine child codes $P,Q$ by $B_1$ for union and $B_2$ for composition,
using the reserved intermediate variable as the shared endpoint in the
latter case. For difference, with reserved indices $u,v,w$, return

$$
N\bigl(4,\pi(B_3(P,B_2(Q,T(u,v,w))),N(1,3u))\bigr).
$$

Verify that a stack of pending constructors suffices: both child codes
in the source are smaller than their parent, and the right child starts
with the counter left by the first. Check the difference construction
against Lemma 17. For the reverse implication from a finite relation to
a graph, rename its active values injectively to IRIs and use one fixed
predicate, allowing even a single active value.

## Sources

- Pattern construction and satisfiability equivalence: Xiaowang Zhang, Jan Van den Bussche and François Picalausa, [*On the Satisfiability Problem for SPARQL Patterns*](https://www.jair.org/index.php/jair/article/download/11013/26174), Journal of Artificial Intelligence Research 56 (2016), 403–428, DOI 10.1613/jair.5028, §4.2, pp. 415–416, Lemma 17, its proof and the reduction following it.
