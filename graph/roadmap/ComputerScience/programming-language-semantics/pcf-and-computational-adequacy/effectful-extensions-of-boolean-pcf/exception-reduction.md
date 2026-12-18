# Call-by-value reduction of Boolean PCF with exceptions

Use the Boolean PCF evaluation contexts over extended expressions and values, adding the context forms

$$
\mathbf{raise}\ \mathsf{E}_\tau(C)
\qquad\text{and}\qquad
\mathbf{try}\ C\ \mathbf{with}\ \mathsf{E}_\tau(x)\Rightarrow N.
$$

Here $C$ is an evaluation context, $N$ an expression and $\tau$ a type. Write $C[M]$ for filling its hole with $M$. Keep the base head reductions in these contexts and the rule $C[\mathbf{fail}]\longrightarrow\mathbf{fail}$.

For evaluation contexts $C,D$ and a value $V$, add the step

$$
C[\mathbf{try}\ D[\mathbf{raise}\ \mathsf{E}_\tau(V)]\ \mathbf{with}\ \mathsf{E}_\tau(x)\Rightarrow N]
\longrightarrow C[N[V/x]]
$$

provided no handler for $\mathsf{E}_\tau$ surrounds the hole in $D$. Handlers for other constructors may intervene. The substitution avoids capture: it acts on the argument of a raise and on both parts of a try, lifting under the binder in the handler body only.

These are exactly the rules displayed in §3.1 together with Figure 2. The source prints no step for a try whose protected expression is a value, and none for a raise that no handler for its constructor surrounds. This page follows the displayed rules, so for a value $V$ neither $C[\mathbf{try}\ V\ \mathbf{with}\ \mathsf{E}_\tau(x)\Rightarrow N]$ nor $C[\mathbf{raise}\ \mathsf{E}_\tau(V)]$ with no handler for $\mathsf{E}_\tau$ around the hole of $C$ has a step.

## Depends on

- [Expressions of Boolean PCF with exceptions](exception-expressions.md)
- [Types of Boolean PCF](ty.md)
- [Values of Boolean PCF](is-value.md)
- [Evaluation contexts](ectx.md)
- [Fill](fill.md)
- [Head reductions of Boolean PCF](head-step.md)
- [Call-by-value reduction of Boolean PCF](step.md)
- [Parallel substitution](subst.md)
- [Lift Sub](lift-sub.md)
- [Single](single.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, Figure 2, p. 3 (base steps and substitution notation), and §3.1, pp. 4–5 (evaluation contexts, catch rule and side condition). The [POPL 2025 list of accepted papers](https://popl25.sigplan.org/track/POPL-2025-popl-research-papers#event-overview) (read 18 December 2026) confirms acceptance of the paper, not the text of this revision. All locators refer to v2. The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9(POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
