# Exponential integrability of net maternity

Let $\varphi$ be a nonnegative measurable net maternity function on $[0,\infty)$, extended by zero to negative ages. Use Lebesgue measure and suppose that $\varphi$ is not almost everywhere zero. The **all-exponential-moments condition** is that for every real $s$ the function $a\mapsto e^{-sa}\varphi(a)$ is integrable. In terms of the Lotka transform this requires

$$
f(s)=\int_0^\infty e^{-sa}\varphi(a)\,da<\infty \qquad(s\in\mathbb R).
$$

There is no upper bound on reproductive age in this condition. The [bounded-span hypothesis](../../matrix-population-models/is-net-maternity.md) also requires $\varphi(a)=0$ for all $a$ above some finite age.

## Depends on

- [Measurable function](../../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Integrable function](../../../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Lotka transform](../../matrix-population-models/char-fun.md)

## Sources

- ATLAS, `library/Domains/Biology/Ecology/LotkaCharacteristicRoot.lean`, `charFun` and the `integrable_exp` field of `IsNetMaternity` (lines 48–49 and 55–61). The last-age condition is the separate field `exists_eq_zero_of_gt`.
