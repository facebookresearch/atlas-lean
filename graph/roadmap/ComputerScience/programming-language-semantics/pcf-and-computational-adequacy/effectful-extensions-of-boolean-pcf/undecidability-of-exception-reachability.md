# Reachability for Boolean PCF with exceptions is undecidable

No algorithm decides whether a closed expression of base type in Boolean PCF with exceptions reaches $\mathbf{fail}$ in finitely many call-by-value steps. With the input convention of [Reachability for Boolean PCF with exceptions](exception-reachability.md), this means that no total function on natural numbers computed by a multi-stack machine returns $1$ exactly on the yes-instances among valid inputs.

Undecidability holds even when the only exception constructor allowed in raises and handlers is $\mathsf{E}_{\mathbf{unit}\to\mathbf{unit}}$. Recursion is allowed in this restriction. The restriction concerns exception payloads, not the types of all functions in the program.

## Depends on

- [Reachability for Boolean PCF with exceptions](exception-reachability.md)
- [Expressions of Boolean PCF with exceptions](exception-expressions.md)
- [Typing of Boolean PCF with exceptions](exception-typing.md)
- [Call-by-value reduction of Boolean PCF with exceptions](exception-reduction.md)
- [Programs of Boolean PCF](is-program.md)
- [Base types of Boolean PCF](base-ty.md)
- [Types of Boolean PCF](ty.md)
- [Unit](unit.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Encoding two counters by exception payloads](exception-machine-encoding.md)
- [Machine halting corresponds to reaching the error command](exception-machine-halting.md)
- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. Kobayashi (§3.1, p. 5, after Theorem 3.1) contrasts the recursive translation with the earlier encoding of the untyped lambda calculus: the latter dispenses with recursion but uses payloads of type $(\mathbf{unit}\to\mathbf{unit})\to(\mathbf{unit}\to\mathbf{unit})$. Neither restriction subsumes the other. Remark 3.2 on the same page distinguishes payloads of base type only, for which reachability is decidable.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, Definition 2.1, p. 3 (reachability), §2.2, p. 4 (halting problem), and §3.1, Theorem 3.1 and its proof, p. 5 (undecidability and the first-order restriction). The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 18 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
- Kobayashi, §3.1, p. 5, Theorem 3.1 and the following paragraph, credits the original result to reference [22] on p. 26: Mark Lillibridge, [*Unchecked Exceptions Can Be Strictly More Powerful Than Call/CC*](https://doi.org/10.1023/A:1010020917337), *Higher-Order and Symbolic Computation* 12(1), 1999, pp. 75–104 (not read; unverified).
