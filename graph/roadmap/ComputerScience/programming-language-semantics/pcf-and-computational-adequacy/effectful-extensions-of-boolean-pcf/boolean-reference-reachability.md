# Failure reachability for Boolean PCF with Boolean references

An instance is a closed source expression $M$ of $\mathrm{BPCF}^{\mathrm{ref}}$ with $\varnothing \vdash M : b$ for some $b \in \{\mathbf{unit},\mathbf{bool}\}$. Neither a store nor a context is part of the input. The question is whether

$$
(M,\varnothing) \longrightarrow^* (\mathbf{fail},s)
\quad\text{for some store }s.
$$

The initial store is empty and the star allows any finite number of store reductions, including zero.

**Input convention.** Only the expression supplied in Definition 2.1 is encoded, not a typing derivation or a bound on the run. Use de Bruijn indices as in Boolean PCF. Encode the syntax tree by a natural number whose binary expansion, most significant bit first, starts with a single marker bit $1$ followed by the tree in prefix order. Write a four-bit tag for each node, using the numbers $0$ through $11$ respectively for $\mathbf{fail}$, $()$, $\mathbf{true}$, $\mathbf{false}$, abstraction, variable, application, recursion, conditional, allocation, read and assignment. A variable tag is followed by its index in unary (that many ones and a zero). Visit children in written order, with just the body for each binding form.

## Depends on

- [Boolean PCF and its reachability problem](boolean-pcf-and-its-reachability-problem.md)
- [Base types of Boolean PCF](base-ty.md)
- [Expressions of Boolean PCF](expr.md)
- [Expressions of Boolean PCF with Boolean references](boolean-reference-expressions.md)
- [Typing of Boolean PCF with Boolean references](boolean-reference-typing.md)
- [Store reduction for Boolean PCF with Boolean references](boolean-reference-reduction.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, [*On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*](https://arxiv.org/abs/2411.06086v2), arXiv:2411.06086v2 (2025), §2.1, Definition 2.1, p. 3 (closed input of base type and target), applied in §3.4, Theorem 3.3, p. 10. The empty-store presentation and binary coding are conventions here. The arXiv listing (read 20 December 2026) states the paper was published as [*Proc. ACM Program. Lang.* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
