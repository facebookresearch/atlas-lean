# Cost-effective emissions start higher and reach zero earlier than cost-benefit emissions

Compare the two constrained emissions paths of the source, in the [model without the warming delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md): the [cost-effective path](the-cost-effective-carbon-price-follows-the-hotelling-rule.md), which ignores damages, and the [constrained cost-benefit path](under-a-binding-cumulative-emissions-constraint-the-carbon-price-adds-a-hotelling-premium.md). Before the constraint binds, these satisfy

$$
\dot E_{\mathrm{ce}} = a\Big(E_{\mathrm{ce}} - \frac{\phi}{\varphi}\Big), \qquad \dot E_{\mathrm{cb}} = a\Big(E_{\mathrm{cb}} - \frac{\phi}{\varphi}\Big) + b_0 S_{\mathrm{cb}},
$$

with $a = \rho - n + (\eta - 1)\tilde g$ and $b_0 = \gamma\zeta^2/\varphi > 0$. Both paths start from the same cumulative emissions $S_0$ and exhaust the same budget $\bar S > S_0$.

**Theorem.** Let $a$ be real, $b_0 > 0$, $0 < S_0 < \bar S$ and $t_{\mathrm{ce}}, t_{\mathrm{cb}} > 0$. For $i \in \{\mathrm{ce}, \mathrm{cb}\}$, let $E_i$ and $S_i$ be differentiable on $\mathbb{R}$ with $\dot S_i = E_i$ and $S_i(0) = S_0$, such that:

- $E_{\mathrm{ce}}$ satisfies its equation on $(0, t_{\mathrm{ce}})$, and $E_{\mathrm{cb}}$ satisfies its equation on $(0, t_{\mathrm{cb}})$;
- $E_i(t) > 0$ for $0 \le t < t_i$, and $E_i(t_i) = 0$;
- $S_i(t_i) = \bar S$.

Then:

1. $E_{\mathrm{ce}}(0) > E_{\mathrm{cb}}(0)$;
2. $t_{\mathrm{ce}} < t_{\mathrm{cb}}$;
3. there is $t_1 \in (0, t_{\mathrm{ce}})$ with $E_{\mathrm{ce}} > E_{\mathrm{cb}}$ on $[0, t_1)$ and $E_{\mathrm{ce}} < E_{\mathrm{cb}}$ on $(t_1, t_{\mathrm{ce}}]$.

**Proof.** Put $d = E_{\mathrm{cb}} - E_{\mathrm{ce}}$ on $[0, t^\ast]$, where $t^\ast = \min(t_{\mathrm{ce}}, t_{\mathrm{cb}})$. Subtracting the two equations, $\dot d = ad + b_0 S_{\mathrm{cb}}$ on $(0, t^\ast)$. Since $\dot S_{\mathrm{cb}} = E_{\mathrm{cb}} > 0$ on $[0, t_{\mathrm{cb}})$, the [mean value theorem](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md) shows that $S_{\mathrm{cb}}$ is increasing there, so $S_{\mathrm{cb}} \ge S_0 > 0$. Hence $(de^{-at})' = b_0 S_{\mathrm{cb}}e^{-at} > 0$ on $(0, t^\ast)$, and by the mean value theorem $de^{-at}$ is strictly increasing on $[0, t^\ast]$.

(i) *Once $d(s) \ge 0$ for some $s \in [0, t^\ast)$, $d > 0$ on $(s, t^\ast]$*, because $de^{-at}$ is strictly increasing.

*Part 1.* Suppose $d(0) \ge 0$. By (i), $E_{\mathrm{cb}} > E_{\mathrm{ce}}$ on $(0, t^\ast]$. If $t_{\mathrm{cb}} < t_{\mathrm{ce}}$, then $t^\ast = t_{\mathrm{cb}}$ and

$$
0 = E_{\mathrm{cb}}(t_{\mathrm{cb}}) > E_{\mathrm{ce}}(t_{\mathrm{cb}}) > 0,
$$

which is impossible. If $t_{\mathrm{ce}} \le t_{\mathrm{cb}}$, then $S_{\mathrm{cb}} - S_{\mathrm{ce}}$ has derivative $d > 0$ on $(0, t_{\mathrm{ce}})$ and vanishes at $0$, so

$$
S_{\mathrm{cb}}(t_{\mathrm{ce}}) > S_{\mathrm{ce}}(t_{\mathrm{ce}}) = \bar S.
$$

But $S_{\mathrm{cb}}$ is nondecreasing on $[0, t_{\mathrm{cb}}]$, so

$$
S_{\mathrm{cb}}(t_{\mathrm{ce}}) \le S_{\mathrm{cb}}(t_{\mathrm{cb}}) = \bar S,
$$

a contradiction. Hence $d(0) < 0$.

*Part 2.* Suppose $t_{\mathrm{cb}} \le t_{\mathrm{ce}}$, so $t^\ast = t_{\mathrm{cb}}$. If $d < 0$ on $[0, t_{\mathrm{cb}})$, then $S_{\mathrm{ce}} - S_{\mathrm{cb}}$ has positive derivative there and vanishes at $0$, so $S_{\mathrm{ce}}(t_{\mathrm{cb}}) > \bar S$. Since $S_{\mathrm{ce}}$ is nondecreasing on $[0, t_{\mathrm{ce}}]$, this gives $S_{\mathrm{ce}}(t_{\mathrm{ce}}) > \bar S$, a contradiction. Otherwise $d(s) \ge 0$ for some $s < t_{\mathrm{cb}}$, and by (i) $d(t_{\mathrm{cb}}) > 0$, that is

$$
E_{\mathrm{ce}}(t_{\mathrm{cb}}) < E_{\mathrm{cb}}(t_{\mathrm{cb}}) = 0.
$$

This contradicts $E_{\mathrm{ce}} \ge 0$ on $[0, t_{\mathrm{ce}}]$. Hence $t_{\mathrm{ce}} < t_{\mathrm{cb}}$.

*Part 3.* Now $t^\ast = t_{\mathrm{ce}}$, and $d(t_{\mathrm{ce}}) = E_{\mathrm{cb}}(t_{\mathrm{ce}}) - 0 > 0$ while $d(0) < 0$. Let $t_1$ be the least zero of $d$ in $(0, t_{\mathrm{ce}})$, which exists because $d$ is continuous. Then $d < 0$ on $[0, t_1)$, and by (i) $d > 0$ on $(t_1, t_{\mathrm{ce}}]$.

This is the source's Proposition 5, with its argument in Appendix E: emissions fall faster on the cost-effective path, because $b_0 S_{\mathrm{cb}} > 0$. The theorem makes explicit the hypotheses that argument uses. Both paths stay positive until they first reach zero, at which time the budget is exhausted, and cumulative emissions are positive. The proof uses only $b_0 S_{\mathrm{cb}} > 0$. As the source notes, the same holds with $b_0 S_{\mathrm{cb}}$ replaced by any positive marginal-damage term.

## Depends on

- [Peak warming when warming responds instantly to cumulative emissions](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md)
- [The cost-effective carbon price follows the Hotelling rule](the-cost-effective-carbon-price-follows-the-hotelling-rule.md)
- [Under a binding cumulative-emissions constraint the carbon price adds a Hotelling premium](under-a-binding-cumulative-emissions-constraint-the-carbon-price-adds-a-hotelling-premium.md)

## Proof depends on

- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/rolle-s-theorem-and-the-mean-value-theorem/mean-value-theorem.md)

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Section 4.2, Proposition 5, printed p. 123; Appendix E (the comparison of (48) with the constrained cost-benefit equation), printed p. 128.
