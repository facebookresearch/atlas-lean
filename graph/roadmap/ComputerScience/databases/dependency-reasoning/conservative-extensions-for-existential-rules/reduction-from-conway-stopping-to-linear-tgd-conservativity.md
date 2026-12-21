# Reduction from Conway function stopping to conservativity for linear TGDs

The complement of the Conway function stopping problem (restricted to functions fixing $1$ and mapping $2$ to $3$) reduces computably both to hom-conservativity and to CQ-conservativity for finite sets of linear tuple-generating dependencies, using the empty data schema.

**Lemma.** There is a computable map (computed by a multi-stack Turing machine on encoded inputs) that sends every finite sequence of positive integers $\gamma, \alpha_0, \beta_0, \dots, \alpha_{\gamma-1}, \beta_{\gamma-1}$ defining a [Conway function](../../../../TheoryOfComputation/computability/generalized-collatz-problem/conway-functions.md) $F$ with $F(1) = 1$ and $F(2) = 3$ to a quadruple $(T_1, T_2, \Sigma_D, \Sigma_Q)$ consisting of finite sets $T_1$ and $T_2$ of linear [tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md) and finite schemas $\Sigma_D = \emptyset$ and $\Sigma_Q$ such that the following three conditions are equivalent:

1. $F$ does not stop;
2. $T_2$ is $\Sigma_D, \Sigma_Q$-hom-conservative over $T_1$;
3. $T_2$ is $\Sigma_D, \Sigma_Q$-CQ-conservative over $T_1$.

## Depends on

- [Conservative extensions and triviality for tuple-generating dependencies](conservative-extensions-and-triviality-for-tgds.md)
- [Conway functions](../../../../TheoryOfComputation/computability/generalized-collatz-problem/conway-functions.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Pyramus-Thisbe rules and river databases](pyramus-thisbe-rules-and-river-databases.md)
- [Pyramus-Thisbe homomorphism criterion for river databases](pyramus-thisbe-homomorphism-criterion-for-rivers.md)
- [Universality of the restricted chase for tuple-generating dependencies](universality-of-the-restricted-chase-for-tgds.md)
- [Hom-conservativity implies CQ-conservativity](hom-conservativity-implies-cq-conservativity.md)
- [Characterization of CQ-conservativity via homomorphism limits](cq-conservativity-via-homomorphism-limits.md)

## Sources

- Jean Christoph Jung, Carsten Lutz and Jerzy Marcinkowski, "Conservative Extensions for Existential Rules", *Proceedings of the 19th International Conference on Principles of Knowledge Representation and Reasoning (KR 2022)*, pp. 195–204, 2022, <https://doi.org/10.24963/kr.2022/20>, open-access PDF at <https://proceedings.kr.org/2022/20/kr2022-0020-jung-et-al.pdf>: Section 4.2 (p. 199) and Section 4.3 (Lemma 4 and the paragraph following it, pp. 199–200); full proof in arXiv:2202.05689v1, <https://arxiv.org/abs/2202.05689v1>, Sections 4.2 and 4.3 and Appendices C.1 and C.2. The printed rules of Section 4.3 (in both versions) omit the following steps, which the construction needs: reducing each fraction $\alpha_k / \beta_k$ to lowest terms $\alpha'_k / \beta'_k$ before forming the block rules, so that $\beta'_k \mid k$ as well as $\beta'_k \mid \gamma$; a direct one-block bridge-to-bridge rule whenever $k \equiv \beta'_k \pmod{\gamma}$; the argument order $\mathrm{Encounter}(b', b)$ in $\mathrm{End}$; and the bridge atoms for $b_0$ in $\mathrm{Start}$.
