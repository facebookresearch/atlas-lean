# Typing of Boolean PCF with exceptions

For a typing context $\Gamma$, extended expressions $M,N$ and simple types $\tau,\sigma$, keep the Boolean PCF typing rules on the extended grammar. Add the following rules to generate the judgement $\Gamma\vdash M:\sigma$:

$$
\frac{\Gamma\vdash M:\tau}
     {\Gamma\vdash \mathbf{raise}\ \mathsf{E}_\tau(M):\sigma}
\qquad
\frac{\Gamma\vdash M:\sigma\qquad \Gamma,x:\tau\vdash N:\sigma}
     {\Gamma\vdash \mathbf{try}\ M\ \mathbf{with}\ \mathsf{E}_\tau(x)\Rightarrow N:\sigma}.
$$

The result type of a raise is arbitrary. In a handler, the protected expression and the handler body must agree in result type, which need not be the payload type.

## Depends on

- [Expressions of Boolean PCF with exceptions](exception-expressions.md)
- [Types of Boolean PCF](ty.md)
- [Typing of Boolean PCF](has-type.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, pp. 2–3 (the underlying simply typed language), and §3.1, p. 4 (the two additional typing rules). The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 18 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
