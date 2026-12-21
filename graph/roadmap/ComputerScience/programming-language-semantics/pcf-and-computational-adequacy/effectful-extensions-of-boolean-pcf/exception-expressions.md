# Expressions of Boolean PCF with exceptions

Keep the types of Boolean PCF. Each type $\tau$ has one fixed exception constructor $\mathsf{E}_\tau$; there is no dynamic allocation of constructors.

Extend the expression grammar recursively with two forms:

- $\mathbf{raise}\ \mathsf{E}_\tau(M)$, where $M$ supplies the payload;
- $\mathbf{try}\ M\ \mathbf{with}\ \mathsf{E}_\tau(x)\Rightarrow N$, where $x$ binds the payload in $N$ only.

Here $M$ and $N$ range over extended expressions, as do the subexpressions in the old grammar. The value forms are unchanged, with extended bodies for abstractions. In the de Bruijn convention of the base syntax, the new binder has index $0$ in $N$.

## Depends on

- [Types of Boolean PCF](ty.md)
- [Expressions of Boolean PCF](expr.md)
- [Values of Boolean PCF](is-value.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, p. 2 (base grammar), and §3.1, p. 4, including footnote 5 (constructors and added forms). The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 18 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
