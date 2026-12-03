# The generalized Hosios condition

In the [standard matching model with surplus-sharing wages](../three-wage-mechanisms-in-a-matching-model/standard-matching-model-with-surplus-sharing-wages.md), consider an equilibrium allocation with $\Delta U > 0$ at which the
[efficiency term](../welfare-effects-of-tightness-in-a-matching-model/efficiency-term-of-a-feasible-allocation.md) $E$ is defined, with $0 < \eta < 1$, and let $A = \frac{\Delta U}{\phi\,w} + R\,(1 + \varepsilon^f)$. Suppose $A > 0$. Then $E > 0$ if and only if

$$\beta > \frac{\eta + (1 - \eta)\,A}{\eta + (1 - \eta)\,A\,\big(1 + 1/\Delta U\big)},$$

and $E = 0$ (respectively $E < 0$) exactly when equality (respectively the reverse inequality) holds. If moreover $U(c) = c$ and $R = 0$, the
condition reads $\beta > \eta$.

Proof: $E = A - \frac{\eta}{1 - \eta}\,\tau$, so $E > 0$ if and only if $\eta\,\tau < (1 - \eta)\,A$. The equilibrium condition of the standard model gives
$\tau = \frac{(1 - \beta)\,\Delta U}{\beta - (1 - \beta)\,\Delta U}$, with a positive denominator because $\Delta U < \beta/(1 - \beta)$. Multiplying by the denominator,

$$E > 0 \iff \eta(1 - \beta)\Delta U < (1 - \eta) A\,(\beta - (1 - \beta)\Delta U) \iff \Delta U\,(\eta + (1 - \eta)A) < \beta\,\big[\eta\Delta U + (1 - \eta)A(1 + \Delta U)\big];$$

the bracket is positive,
and dividing by it and by $\Delta U$ gives the condition; the same steps with equalities or reversed inequalities give the other cases. In this
model the notional wage $1/(1 + \tau)$ equals the bargained wage $w$, since $(1 + \tau)\,w = 1$ in equilibrium. If $U(c) = c$, then $\phi = 1$ and $\Delta U = c^e - c^u = (1 - R)\,w$; with $R = 0$, $A = 1$ and $\Delta U = w = 1 - \frac{1 - \beta}{\beta}\,w$, so $w = \beta$, and the condition becomes
$\beta > \beta/(\beta + 1 - \eta)$, that is $\beta > \eta$.

## Depends on

- [The standard matching model with surplus-sharing wages](../three-wage-mechanisms-in-a-matching-model/standard-matching-model-with-surplus-sharing-wages.md)
- [The efficiency term of a feasible allocation](../welfare-effects-of-tightness-in-a-matching-model/efficiency-term-of-a-feasible-allocation.md)

## Proof depends on

None beyond the definitions it depends on; the proof is the algebra on this page.

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section IV.A, condition (28) and footnote 6, and the traditional Hosios condition in the risk-neutral case. $A > 0$ is stated
  as a hypothesis so that the direction of the inequality is determined; the condition is implicit, since its right side depends on the
  equilibrium.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, proposition and equation locators above were read there.
