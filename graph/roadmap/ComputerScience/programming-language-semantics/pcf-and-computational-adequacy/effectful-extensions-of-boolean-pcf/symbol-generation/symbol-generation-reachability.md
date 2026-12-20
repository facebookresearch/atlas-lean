# Reachability for Boolean PCF with symbol generation

An input is a closed source expression $M$ of $\mathrm{BPCF}_{\mathrm{sym}}$ with $\vdash M:b$ for some $b\in\{\mathbf{unit},\mathbf{bool}\}$. The extension adds $\mathbf{sym}$ to the grammar of types, not to that of the result types $b$ in the reachability question. There is no bound on the order of the types used inside $M$.

The answer is yes exactly when $M\longrightarrow^*\mathbf{fail}$: some finite sequence of the extended call-by-value steps ends at the error command. Zero steps are allowed, so $\mathbf{fail}$ itself is a yes-instance. The input supplies neither run-time labels nor a surrounding context.

**Coding convention for this page.** Encode the syntax tree in prefix order. Use four-bit binary tags numbered from 0 in this order: error, unit, true, false, variable, abstraction, application, recursive function, conditional, generator, equality. A variable tag is followed by $1^n0$ for de Bruijn index $n$; for all other tags write the subtrees in syntax order, with just the body for either binding form. Prefix the whole string by a single 1 and read it as a binary natural number. The set to decide consists exactly of the codes of yes-instances; other numbers are outside the set.

## Depends on

- [Boolean PCF and its reachability problem](../boolean-pcf-and-its-reachability-problem.md)
- [Base types of Boolean PCF](../base-ty.md)
- [Expressions of Boolean PCF](../expr.md)
- [Programs of Boolean PCF](../is-program.md)
- [Multi-step reduction](../steps.md)
- [Boolean PCF with symbol generation](boolean-pcf-with-symbol-generation.md)
- [Call-by-value reduction with symbol generation](symbol-generation-reduction.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.1, pp. 2–3, Definition 2.1 and Remark 2.1 (inputs and target), and §3.3, pp. 8–9 (extended types, terms and steps). The arXiv listing (read 20 December 2026) states the paper was published as [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
