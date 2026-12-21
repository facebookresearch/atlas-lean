# The average effect on the treated is the weighted average effect with propensity weights

In the setting of [treatment effects under unconfoundedness](treatment-effects-under-unconfoundedness-and-weighting-estimators.md), suppose $P(T = 1) > 0$ and (CU) holds for $U = Y(0)$ and $U = Y(1)$.

**Theorem.**

$$
\tau_{\mathrm{treated}} = E[\tau(X) \mid T = 1] = E[p^*(X)\, \tau(X)] / E[p^*(X)].
$$

In other words, $\tau_{\mathrm{treated}}$ is $\tau_{\mathrm{wate}}$ with weight function $g = p^*$.

**Proof.** Since $\{T = 1\}$ has indicator $T$, $E[V \mid T = 1] = E[V T] / P(T = 1)$ for integrable $V$, and $P(T = 1) = E[T] = E[p^*(X)]$ because the conditional expectation has the same integral as the variable over the whole space. For $t \in \{0, 1\}$, the same fact and (CU) give $E[Y(t) T] = E\{E[Y(t) T \mid X]\} = E[\mu_t(X)\, p^*(X)]$. Moreover, taking out what is known and then integrating, $E[\mu_t(X) T] = E\{\mu_t(X)\, E[T \mid X]\} = E[\mu_t(X)\, p^*(X)]$, where $\mu_t(X) T$ is integrable because $|\mu_t(X) T| \le |\mu_t(X)|$. Subtracting the cases $t = 0, 1$,

$$
E[(Y(1) - Y(0)) T] = E[p^*(X)\, \tau(X)] = E[\tau(X)\, T],
$$

and dividing by $P(T = 1) = E[p^*(X)]$ gives both equalities.

The source writes the argument with conditional distributions, under full unconfoundedness; the proof above uses only (CU) for $Y(0)$ and $Y(1)$, as the source notes in its discussion of mean independence.

## Depends on

- [Treatment effects under unconfoundedness and weighting estimators](treatment-effects-under-unconfoundedness-and-weighting-estimators.md)

## Proof depends on

- [The conditional expectation has the integrals of the function over the conditioning σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/set-integral-cond-exp.md): with the whole space as the set, $E\{E[V \mid X]\} = E[V]$.
- [Taking out what is known](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md): $E[h(X)\, T \mid X] = h(X)\, E[T \mid X]$.

## Sources

- K. Hirano, G. W. Imbens and G. Ridder, "Efficient estimation of average treatment effects using the estimated propensity score", *Econometrica* 71(4):1161–1189, 2003, <https://doi.org/10.1111/1468-0262.00442>: Section 4.3, the derivation preceding equation (17).
