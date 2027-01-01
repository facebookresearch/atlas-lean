# Call-by-value reduction with symbol generation

In $\mathrm{BPCF}_{\mathrm{sym}}$, extend the evaluation contexts $E$ by $E = M$ and $\ell = E$, where $M$ is any run-time expression and $\ell$ is a label. Thus evaluation of the right operand waits for the left to yield a label.

Keep the Boolean PCF reduction rules, including propagation of $\mathbf{fail}$, over the extended expressions, values and contexts. As a convention here, substitution acts on both operands of a test and leaves generators and labels unchanged. In addition, writing $E[M]$ for filling the hole, allow exactly these steps:

$$
\begin{aligned}
E[\mathbf{gensym}()] &\longrightarrow E[\ell] &&\text{if }\ell\text{ does not occur in }E,\\
E[\ell = \ell] &\longrightarrow E[\mathbf{true}],\\
E[\ell_1 = \ell_2] &\longrightarrow E[\mathbf{false}] &&\text{if }\ell_1\ne\ell_2.
\end{aligned}
$$

Freshness concerns the entire current context, not a history of labels previously generated. In the empty context any label is admissible.

## Depends on

- [Boolean PCF with symbol generation](boolean-pcf-with-symbol-generation.md)
- [Parallel substitution](../subst.md)
- [Evaluation contexts](../ectx.md)
- [Fill](../fill.md)
- [Head reductions of Boolean PCF](../head-step.md)
- [Call-by-value reduction of Boolean PCF](../step.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/abs/2411.06086v2), §2.1, Figure 2, p. 3 (inherited rules), and §3.3, p. 9 (equality contexts, generation and comparison). The substitution clauses for the added forms spell out the convention here. The arXiv listing (read 20 December 2026) states the paper was published as [Proc. ACM Program. Lang. 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
