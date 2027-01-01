# Triviality for guarded TGDs is undecidable

No algorithm decides, given a finite set of guarded tuple-generating dependencies together with a data schema and a query schema, whether it is trivial in either the homomorphism-based or the conjunctive-query-based sense.

**Theorem (Jung, Lutz and Marcinkowski).** Neither the [hom-triviality problem nor the CQ-triviality problem](conservative-extensions-and-triviality-for-tgds.md) for guarded tuple-generating dependencies is decidable: no multi-stack Turing machine decides, given a finite set $T$ of guarded TGDs and finite schemas $\Sigma_D$ and $\Sigma_Q$, whether $T$ is $\Sigma_D, \Sigma_Q$-hom-trivial, and none decides whether $T$ is $\Sigma_D, \Sigma_Q$-CQ-trivial.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Stopping of Conway functions is undecidable](../../../../TheoryOfComputation/computability/generalized-collatz-problem/stopping-of-conway-functions-is-undecidable.md)
- [Reduction from Conway function stopping to triviality for guarded TGDs](reduction-from-conway-stopping-to-guarded-tgd-triviality.md)
- [Hom-triviality and CQ-triviality coincide](hom-triviality-and-cq-triviality-coincide.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 4, Theorem 2, Point 3, p. 198; full proof in arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 4 and Appendix C.3.
