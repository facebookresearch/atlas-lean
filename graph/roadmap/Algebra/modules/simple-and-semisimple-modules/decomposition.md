# Decomposition of a semisimple module into simple modules

Let $R$ be an associative ring with identity and $M$ a left $R$-module. Then $M$ is
semisimple if and only if there exists a set $\mathcal S$ of simple submodules of $M$
and an $R$-linear isomorphism

$$
M\ \cong\ \bigoplus_{S\in\mathcal S} S.
$$

The direct sum on the right consists of families with finite support. The index set
need not be finite, and for $M=0$ one may take it to be empty.

## Sources

- Rutgers, [*Mathematics 552, Algebra II*](https://sites.math.rutgers.edu/~tunnell/courses/552/552-sp21/AWnew.pdf), Spring 2021, §1.4, definition and first lemma, conditions (2)–(3), p. 2 (direct sums of simple submodules and complements for arbitrary left modules).
- P. Etingof et al., [*Introduction to representation theory*](https://arxiv.org/abs/0901.0827v5), arXiv:0901.0827v5, Definition 2.1, p. 23.
- The statement on this page is proved here in Mathlib: [isSemisimpleModule_iff_exists_linearEquiv_dfinsupp](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/Basic.lean#L385 "isSemisimpleModule_iff_exists_linearEquiv_dfinsupp").
