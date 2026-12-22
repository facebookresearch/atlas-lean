# Reduction from Conway function stopping to triviality for guarded TGDs

The complement of the Conway function stopping problem (restricted to functions fixing $1$ and mapping $2$ to $3$) reduces computably to hom-triviality for finite sets of guarded tuple-generating dependencies.

**Lemma.** There is a computable map (computed by a multi-stack Turing machine on encoded inputs) that sends every finite sequence of positive integers $\gamma, \alpha_0, \beta_0, \dots, \alpha_{\gamma-1}, \beta_{\gamma-1}$ defining a [Conway function](../../../../TheoryOfComputation/computability/generalized-collatz-problem/conway-functions.md) $F$ with $F(1) = 1$ and $F(2) = 3$ to a triple $(T, \Sigma_D, \Sigma_Q)$ consisting of a finite set $T$ of guarded [tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md) and finite schemas $\Sigma_D$ and $\Sigma_Q$ such that $F$ does not stop if and only if $T$ is $\Sigma_D, \Sigma_Q$-hom-trivial.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)
- [Conway functions](../../../../TheoryOfComputation/computability/generalized-collatz-problem/conway-functions.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Pyramus-Thisbe rules and river databases](pyramus-thisbe-rules-and-river-databases.md)
- [Pyramus-Thisbe homomorphism criterion for river databases](pyramus-thisbe-homomorphism-criterion-for-rivers.md)
- [Universality of the restricted chase for tuple-generating dependencies](universality-of-the-restricted-chase-for-tgds.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 4.3, p. 200; full construction and proof in arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Section 4.2, Section 4.3 and Appendix C.3. Appendix C.3 builds its guarded rules from $T_{\mathrm{rec}}$ and $T_{\mathrm{proj}}$ of Section 4.3, so the same steps omitted from the printed rules apply: reducing each fraction $\alpha_k / \beta_k$ to lowest terms $\alpha'_k / \beta'_k$, so that $\beta'_k \mid k$ as well as $\beta'_k \mid \gamma$, a direct one-block bridge-to-bridge rule whenever $k \equiv \beta'_k \pmod{\gamma}$, and the $\mathrm{Start}$ and $\mathrm{End}$ corrections.
