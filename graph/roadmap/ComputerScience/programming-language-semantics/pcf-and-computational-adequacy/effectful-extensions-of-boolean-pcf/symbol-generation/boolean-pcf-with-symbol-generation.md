# Boolean PCF with symbol generation

The language $\mathrm{BPCF}_{\mathrm{sym}}$ extends the simple types of Boolean PCF by one atomic type $\mathbf{sym}$. It can occur on either side of an arrow. The old expression forms and typing rules range over the extended syntax and types, with two new source expressions:

- In any typing context $\Gamma$, the generator $\mathbf{gensym}()$ has type $\mathbf{sym}$.
- The test $M_1 = M_2$ has type $\mathbf{bool}$ in a context $\Gamma$ precisely when both operands have type $\mathbf{sym}$ in that context. Equality is not available at function types.

During evaluation an expression may also contain labels $\ell$ from a countably infinite set. A label is not a source literal. As a convention here, labels are values of type $\mathbf{sym}$ at run time. The source introduces them as run-time expressions without separately extending the value grammar or giving a typing rule for them.

## Depends on

- [Types of Boolean PCF](../ty.md)
- [Expressions of Boolean PCF](../expr.md)
- [Values of Boolean PCF](../is-value.md)
- [Typing of Boolean PCF](../has-type.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.1, pp. 2–3 (underlying language), and §3.3, pp. 8–9 (new forms, typing and run-time labels). The arXiv listing (read 20 December 2026) states the paper was published as [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
