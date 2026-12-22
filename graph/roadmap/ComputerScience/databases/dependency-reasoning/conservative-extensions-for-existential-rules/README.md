# Conservative extensions for existential rules

Conservative extension and triviality problems for tuple-generating dependencies (existential rules) with respect to a data schema $\Sigma_D$ and a query schema $\Sigma_Q$, in both the homomorphism-based and conjunctive-query-based senses.

Hom-conservativity implies CQ-conservativity, whereas the converse fails already for linear frontier-one TGDs (Jung, Lutz and Marcinkowski, KR 2022, Section 3, Example 1, p. 197); for triviality (conservativity over the empty set of TGDs) the two notions coincide. Both hom-conservativity and CQ-conservativity are undecidable for linear TGDs, and triviality is undecidable for guarded TGDs, via reductions from the stopping problem for Conway functions using the Pyramus-Thisbe river construction. By contrast, the same paper proves that triviality for linear TGDs is PSPACE-complete (and coNP-complete for bounded relation arity; Theorem 4, p. 200) and that hom- and CQ-conservativity for frontier-one TGDs are decidable in 3EXPTIME and 2EXPTIME-hard (Theorem 5, p. 201).

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)
- [Universality of the restricted chase for tuple-generating dependencies](universality-of-the-restricted-chase-for-tgds.md)
- [Hom-conservativity implies CQ-conservativity](hom-conservativity-implies-cq-conservativity.md)
- [Characterization of CQ-conservativity via homomorphism limits](cq-conservativity-via-homomorphism-limits.md)
- [Homomorphism limits into finite instances yield homomorphisms](homomorphism-limits-into-finite-instances.md)
- [Hom-triviality and CQ-triviality coincide](hom-triviality-and-cq-triviality-coincide.md)
- [Pyramus-Thisbe rules and river databases](pyramus-thisbe-rules-and-river-databases.md)
- [Pyramus-Thisbe homomorphism criterion for river databases](pyramus-thisbe-homomorphism-criterion-for-rivers.md)
- [Reduction from Conway function stopping to conservativity for linear TGDs](reduction-from-conway-stopping-to-linear-tgd-conservativity.md)
- [Reduction from Conway function stopping to triviality for guarded TGDs](reduction-from-conway-stopping-to-guarded-tgd-triviality.md)
- [Hom-conservativity for linear TGDs is undecidable](hom-conservativity-for-linear-tgds-is-undecidable.md)
- [CQ-conservativity for linear TGDs is undecidable](cq-conservativity-for-linear-tgds-is-undecidable.md)
- [Triviality for guarded TGDs is undecidable](triviality-for-guarded-tgds-is-undecidable.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Sections 2–6 (Definitions, Theorem 1, Lemmas 1–3, Theorem 2, Theorem 3, Section 4, Theorem 4 and Theorem 5); full version with appendix read as arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>.
