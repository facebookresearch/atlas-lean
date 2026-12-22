# Reachability for Boolean PCF with exceptions

An input is a closed expression $M$ of Boolean PCF with exceptions such that $\vdash M:b$ for some base type $b$, either $\mathbf{unit}$ or $\mathbf{bool}$. The question is whether

$$
M\longrightarrow^*\mathbf{fail}
$$

in the extended reduction relation. The sequence may be empty. The target is the error command itself, not an uncaught exception.

**Input convention for this page.** Use the natural number with binary expansion consisting of a leading $1$ followed by the syntax tree in prefix order. Write each tag $i$ as $1^i0$. Assign consecutive tags starting at $0$ to error, unit value, true, false, variable, abstraction, application, fixed point, conditional, raise, try, unit type, Boolean type and arrow. A variable is followed by its de Bruijn index in the same unary code. Write children in syntax order, omitting binder names and putting the payload type first for raise and try. Only codes of the specified inputs require an answer.

## Depends on

- [Expressions of Boolean PCF with exceptions](exception-expressions.md)
- [Typing of Boolean PCF with exceptions](exception-typing.md)
- [Call-by-value reduction of Boolean PCF with exceptions](exception-reduction.md)
- [Base types of Boolean PCF](base-ty.md)
- [Programs of Boolean PCF](is-program.md)
- [Multi-step reduction](steps.md)
- [Boolean PCF and its reachability problem](boolean-pcf-and-its-reachability-problem.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, Definition 2.1, p. 3 (input and target), and §3.1, pp. 4–5 (exception language and Theorem 3.1); the binary representation is a convention here. The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 18 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
