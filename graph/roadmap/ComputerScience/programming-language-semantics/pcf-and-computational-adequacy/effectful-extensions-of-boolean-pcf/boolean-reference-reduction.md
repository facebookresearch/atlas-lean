# Store reduction for Boolean PCF with Boolean references

Kobayashi leaves the standard reduction rules implicit in §3.4. The convention here keeps the evaluation order and error propagation of Fig. 2. It records the store explicitly rather than passing it as a function as in Remark 3.4: allocation extends the store at a fresh location, dereference looks up the current entry, and assignment evaluates the location before the new contents and returns unit.

A configuration $(M,s)$ pairs a run-time expression with a store, a finite partial map from locations $\ell \in \mathbb N$ to Booleans. Locations are additional values at run time only. All locations in $M$ belong to $\operatorname{dom}(s)$. Substitution acts on the operands of the three new forms and leaves locations unchanged.

Use the Boolean PCF evaluation contexts with run-time expressions and values, adding

$$
E ::= \cdots \mid \mathbf{ref}\ E \mid {!E} \mid E := M \mid \ell := E .
$$

Write $E[M]$ for filling the hole. Each Boolean PCF head reduction, extended to these expressions and values, applies in any such $E$ without changing $s$. The error rule sends $(E[\mathbf{fail}],s)$ to $(\mathbf{fail},s)$. The remaining steps are as follows, where $v$ is a Boolean value and $s[\ell \mapsto v]$ sets the entry at $\ell$ to $v$ and leaves every other entry unchanged:

$$
\begin{aligned}
(E[\mathbf{ref}\ v],s) &\longrightarrow (E[\ell],s[\ell \mapsto v]) && (\ell \notin \operatorname{dom}(s)), \\
(E[{!\ell}],s) &\longrightarrow (E[s(\ell)],s) && (\ell \in \operatorname{dom}(s)), \\
(E[\ell := v],s) &\longrightarrow (E[()],s[\ell \mapsto v]) && (\ell \in \operatorname{dom}(s)).
\end{aligned}
$$

## Depends on

- [Expressions of Boolean PCF with Boolean references](boolean-reference-expressions.md)
- [Values of Boolean PCF](is-value.md)
- [Parallel substitution](subst.md)
- [Evaluation contexts](ectx.md)
- [Fill](fill.md)
- [Head reductions of Boolean PCF](head-step.md)
- [Call-by-value reduction of Boolean PCF](step.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, [*On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*](https://arxiv.org/abs/2411.06086v2), arXiv:2411.06086v2 (2025), §2.1, Fig. 2, p. 3 (contexts, ordinary steps and error propagation), and §3.4, p. 10 (fresh cells and the store-passing clauses of Remark 3.4 for allocation, lookup and left-to-right assignment). The arXiv listing (read 20 December 2026) states the paper was published as [*Proc. ACM Program. Lang.* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified), and the [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 20 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2.
