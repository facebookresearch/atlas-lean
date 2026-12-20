# Conjunctive query entailment over quad-systems with bridge rules is undecidable

For the Simple local semantics, the CCQ entailment problem over unrestricted quad-systems is undecidable on the inputs in which no blank node occurs: with the URIs, the literals and the variables each taken from a countably infinite set listed by a fixed computable enumeration, and the inputs (a finite quad-system, a CCQ and a vector of constants, none of them containing a blank node) encoded as natural numbers by a fixed coding of finite lists of these symbols that makes them a primcodable type (both the encoding and the decoding are primitive recursive), no multi-stack machine decides whether the vector is a certain answer to the query over the quad-system. This holds already for the inputs whose quad-system has a single context identifier and a single quad, whose rules each have at most one existentially quantified variable, and whose query is a Boolean CCQ with two quad patterns.

## Remarks

The source's claims beyond the statement above. Theorem 1 of the source states the undecidability for whichever local semantics has been fixed among those that meet the requirements of its Section 2 (Joseph, Kuper and Serafini, arXiv:1406.0893v1, Sections 2 and 3). The proof in Appendix A does not cover every such local semantics, so this general form is not settled. For context-acyclic quad-systems, those whose context dependency graph has no cycle through a context in which some rule head has a quad pattern with an existentially quantified variable, the same paper shows that CCQ entailment has PTIME-complete data complexity and 2EXPTIME-complete combined complexity (Section 4, the definition before Example 1, and Theorem 2). That result is stated for the paper's rule syntax, in which a rule may have an empty head: its 2EXPTIME-hardness proof uses such a rule and reads it as the negation of the rule's body (Appendix B, p. 21).

## Depends on

- [Quad-systems and entailment of contextualized conjunctive queries](quad-systems-and-ccq-entailment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding the intersection of two context-free languages as CCQ entailment](cfg-intersection-as-ccq-entailment.md)
- [Whether two context-free languages intersect is undecidable](../../../../TheoryOfComputation/undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-overlap.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Computed nullable nonterminals of an encoded grammar](../../../../TheoryOfComputation/decision-procedures/computable-reduction-of-context-free-grammars/nullable.md)
- [The nullable nonterminals are computed](../../../../TheoryOfComputation/decision-procedures/computable-reduction-of-context-free-grammars/mem-nullable-iff.md)
- [Reduction of an encoded grammar](../../../../TheoryOfComputation/decision-procedures/computable-reduction-of-context-free-grammars/reduce.md)
- [The reduced grammar generates the language minus the empty word](../../../../TheoryOfComputation/decision-procedures/computable-reduction-of-context-free-grammars/language-reduce.md)
- [The reduced grammar has no empty and no unit productions](../../../../TheoryOfComputation/decision-procedures/computable-reduction-of-context-free-grammars/is-reduced-reduce.md)
- [Reduction is primitive recursive](../../../../TheoryOfComputation/decision-procedures/computable-reduction-of-context-free-grammars/primrec-reduce.md)

## Sources

- Mathew Joseph, Gabriel Kuper and Luciano Serafini, "Query Answering over Contextualized RDF/OWL Knowledge with Forall-Existential Bridge Rules: Attaining Decidability Using Acyclicity", Web Reasoning and Rule Systems (RR 2014), Lecture Notes in Computer Science 8741, pp. 60–75, 2014, <https://doi.org/10.1007/978-3-319-11113-1_5> (not read; unverified); full version arXiv:1406.0893v1, <https://arxiv.org/abs/1406.0893v1>: Theorem 1 in Section 3 ("Query Answering on Quad-Systems") with its proof in Appendix A, which reduces the intersection problem for context-free grammars to CCQ entailment over a quad-system with one context identifier and one quad, in the numbering of that version.
