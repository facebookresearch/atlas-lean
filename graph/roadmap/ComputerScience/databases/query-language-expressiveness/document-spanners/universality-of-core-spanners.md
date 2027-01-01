# Universality and equivalence of core spanners are not semi-decidable

Whether a core spanner representation defines the universal spanner, or whether two define the same spanner, is co-semi-decidable but not semi-decidable; whether one defines a regular spanner is neither.

**Theorem.** Over a fixed alphabet with at least two letters, for [core spanner representations](core-spanners.md):

1. universality ($[\![\rho]\!] = \Upsilon_{\mathsf{SVars}(\rho)}$?) and equivalence ($[\![\rho_1]\!] = [\![\rho_2]\!]$?) are not semi-decidable, but co-semi-decidable;
2. regularity (is $[\![\rho]\!]$ a regular spanner?) is neither semi-decidable nor co-semi-decidable.

All of this holds already for Boolean representations ($\mathsf{SVars}(\rho) = \emptyset$, so that universality asks whether $[\![\rho]\!] = \Upsilon_\emptyset$) in $\mathrm{RGX}^{\{\pi, \zeta^{=}, \cup\}}$: the representations the proof builds are Boolean, as the remark after the proof of Theorem 4.6 notes.

## Depends on

- [Core spanners](core-spanners.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Finite output](../../document-spanners/finite-output.md)
- [Language of an extended regular expression](extended-regular-expression-language.md)
- [Variable-star-free extended regular expressions](variable-star-free-regex.md)
- [Decomposition into regex path languages](variable-star-free-path-decomposition.md)

## Expansion

For the upper bounds, give a uniform procedure that computes the finite output of a core spanner on a word. Enumerate words and compare each output with the full relation on the output schema to recognize non-universality, or compare the two sets of named rows on each word, allowing different schemas, to recognize inequivalence. A schema mismatch alone is not a witness: two representations with different schemas that give no rows on any word are equivalent. Finiteness alone does not supply the evaluator.

For the lower bounds, account for Freydenberger's reductions from machines $X$: universality of the resulting extended regular expressions is not semi-decidable, and their regularity is neither semi-decidable nor co-semi-decidable. Verify that the expressions $\alpha_X$ use one variable and that both its binding and its references occur outside every Kleene star. The path decomposition gives a finite list of regex paths. To complete the translation, establish the effective conversion of each path to a Boolean spanner using functional regex formulas, string-equality selection, and projection, and take their union. This is the conversion in the journal version's Theorem 3.21 (ICDT Lemma 34 and Theorem 36). Transfer universality and equivalence using the universal Boolean spanner, and prove that a Boolean spanner is regular exactly when its accepted language is regular.

Account separately for the two restrictions: the reduction with a uniform bound on the span variables used in the representation, not just on its empty output schema, and the reduction replacing string equality with equal-length selection on the unary strings compared by the construction.

## Sources

- Dominik D. Freydenberger and Mario Holldack, "Document spanners: from expressive power to decision problems", *Theory of Computing Systems* 62(4), 854–898, 2018, <https://doi.org/10.1007/s00224-017-9770-0>; read as the open-access publisher version, <https://link.springer.com/content/pdf/10.1007/s00224-017-9770-0.pdf>: Theorem 4.6 and its proof, using Theorem 3.21, and the remark after the proof (the proof uses only Boolean spanners).
- Dominik D. Freydenberger, "Extended regular expressions: succinctness and decidability", *Theory of Computing Systems* 53(2), 159–193, 2013, <https://doi.org/10.1007/s00224-012-9389-0>: the undecidability results for extended regular expressions used in the proof, as recalled in the proof of Theorem 4.6 of the open-access copy above.
- Dominik D. Freydenberger and Mario Holldack, "Document Spanners: From Expressive Power to Decision Problems", 19th International Conference on Database Theory (ICDT 2016), doi:10.4230/LIPIcs.ICDT.2016.17, Section 2.1, Definitions 1–3, pp. 17:3–17:4; Section 3.3, Definitions 30–31, Lemmas 32 and 34, and Theorem 36, pp. 17:11–17:12; Section 4.2, Theorem 46 and the following remarks, p. 17:14.
