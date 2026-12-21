# Hom-conservativity for linear TGDs is undecidable

No algorithm decides, given two finite sets of linear tuple-generating dependencies together with a data schema and a query schema, whether the second set is hom-conservative over the first.

**Theorem (Jung, Lutz and Marcinkowski).** The [hom-conservativity problem](conservative-extensions-and-triviality-for-tgds.md) for linear tuple-generating dependencies is undecidable: no multi-stack Turing machine decides, given finite sets $T_1$ and $T_2$ of linear TGDs and finite schemas $\Sigma_D$ and $\Sigma_Q$, whether $T_2$ is $\Sigma_D, \Sigma_Q$-hom-conservative over $T_1$.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Stopping of Conway functions is undecidable](../../../../TheoryOfComputation/computability/generalized-collatz-problem/stopping-of-conway-functions-is-undecidable.md)
- [Reduction from Conway function stopping to conservativity for linear TGDs](reduction-from-conway-stopping-to-linear-tgd-conservativity.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 4, Theorem 2, Point 1, p. 198; full proof in arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 4 and Appendix C.1.
