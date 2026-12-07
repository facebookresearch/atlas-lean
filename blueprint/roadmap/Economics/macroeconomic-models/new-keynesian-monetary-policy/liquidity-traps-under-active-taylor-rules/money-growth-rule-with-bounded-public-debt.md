# Money growth rule with bounded public debt

In the setting of [money growth rule under Ricardian fiscal policy](money-growth-rule-under-ricardian-fiscal-policy.md), with money growing at the constant rate $\mu \ge 0$ and steady state $\hat m$,
suppose instead that nominal public debt is an exogenous function of time with

$$0 \le B(t) \le \bar Be^{gt}\quad\text{for all } t \ge 0,\qquad \bar B \ge 0 .$$

A path of real balances $m$ solving the real-balance equation on $[0, \infty)$ is then a perfect-foresight equilibrium only if, with $M(0) > 0$, it satisfies the source's transversality condition

$$\lim_{t\to\infty}\Bigl\{\exp\Bigl[-\int_0^t\bigl(h(m(s)) - \mu\bigr)ds\Bigr]M(0) + \exp\Bigl[-\int_0^th(m(s))\,ds\Bigr]B(t)\Bigr\} = 0 .$$

If $\lim_{m\to\infty}h(m) < \mu$, no solution with $m(0) > \hat m$ that is defined on $[0, \infty)$ satisfies this condition, so none is a perfect-foresight equilibrium.

*Proof.* By part 2 of the linked page, such a solution has $h(m(t)) \to h_\infty = \lim_{m\to\infty}h(m) < \mu$. So $h(m(s)) - \mu < (h_\infty - \mu)/2 < 0$ for all large $s$, the first term tends to $\infty$, and the
second term is nonnegative. $\square$

The source states this exclusion with the nominal interest rate tending to zero along such paths, for any $\mu \ge 0$; the hypothesis $h_\infty < \mu$ makes the first term diverge,
and it holds when $h \to 0$ and $\mu > 0$. With $\mu = 0$ and $h \to 0$ the first term is $\exp(-\int_0^th)M(0)$, which tends to $0$ when $\int_0^\infty h\,ds = \infty$, so that case is not stated
here. The source's statement that the equilibrium under the money growth rule is then unique, and its construction of a switch from a Taylor rule to a
money growth rule at a threshold of real balances, are not stated either.

## Depends on

- [Money growth rule under Ricardian fiscal policy](money-growth-rule-under-ricardian-fiscal-policy.md)

## Proof depends on

None.

## Sources

- J. Benhabib, S. Schmitt-Grohé and M. Uribe, "Avoiding liquidity traps", *Journal of Political Economy* 110(3):535–563, 2002, <https://doi.org/10.1086/339713>, Section VI.B, equations (29) and (33) and the paragraphs after them (printed pp.553–555).
