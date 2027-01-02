# Reduction with shallow or deep handlers

In Boolean PCF with algebraic operations, extend the call-by-value evaluation contexts $E$ by $\sigma_i(E;W)$ and $\mathbf{with}\ H\ \mathbf{handle}\ E$, where $W$ is a value and $H$ a handler. Write $E[N]$ for filling the hole with $N$. Keep the Boolean PCF head steps in these contexts and $E[\mathbf{fail}]\to\mathbf{fail}$.

Add the following steps, also in any outer evaluation context. If $H$ has return clause $\mathbf{return}(x)\mapsto M_0$ and $V$ is a value, then

$$
\mathbf{with}\ H\ \mathbf{handle}\ V\ \to\ M_0[V/x].
$$

Suppose $H$ has clause $\sigma_i(x;c)\mapsto M_i$. Let $F$ be an evaluation context with no handler frame between its hole and its root. For values $V,W$ the operation step is

$$
\mathbf{with}\ H\ \mathbf{handle}\ F[\sigma_i(V;W)]
\ \to\ M_i[V/x,K/c].
$$

With $y$ fresh, the resumption $K$ is

- $\lambda y.F[W\,y]$ for shallow handling;
- $\lambda y.\mathbf{with}\ H\ \mathbf{handle}\ F[W\,y]$ for deep handling.

Substitution is simultaneous and capture-avoiding. The clause body itself runs outside $H$ in both cases. An operation with no enclosing handler has no handling step. Write $\to^*$ for the reflexive transitive closure of the chosen step relation.

## Depends on

- [Boolean PCF with algebraic operations and handlers](language.md)
- [Values of Boolean PCF](../is-value.md)
- [Evaluation contexts](../ectx.md)
- [Fill](../fill.md)
- [Parallel substitution](../subst.md)
- [Head reductions of Boolean PCF](../head-step.md)
- [Call-by-value reduction of Boolean PCF](../step.md)
- [Multi-step reduction](../steps.md)

## Proof depends on

None.

## Sources

- Naoki Kobayashi, *On Decidable and Undecidable Extensions of Simply Typed Lambda Calculus*, [arXiv:2411.06086v2](https://arxiv.org/pdf/2411.06086v2), 2025, §2.1, Figure 2, p. 3 (base reduction and closure), §3.2, pp. 6–7, Figure 4, rules R-Ret, R-SH and R-DH (contexts, clauses and resumptions). The [version record](https://arxiv.org/abs/2411.06086v2) lists [*Proceedings of the ACM on Programming Languages* 9 (POPL), 2025, pp. 1136–1166](https://doi.org/10.1145/3704875) (not read; unverified).
