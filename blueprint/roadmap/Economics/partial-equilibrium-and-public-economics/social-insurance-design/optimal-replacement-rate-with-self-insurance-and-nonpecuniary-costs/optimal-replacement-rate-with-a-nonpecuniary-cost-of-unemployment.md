# The optimal replacement rate with a nonpecuniary cost of unemployment

Modify the [generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md) so that an unemployed worker gets $U(c^u) - z$ for a constant $z$,
and let the utility gain from work be $\Delta U^z = U(c^e) - U(c^u) + z$, which replaces $\Delta U$ in effort supply, labor supply, the equilibrium and
social welfare $SW = l\,\Delta U^z + U(c^u) - z - \psi(e)$; redefine $\varepsilon^m$, $\varepsilon^M$, $\varepsilon^f$ with $\Delta U^z$ in place of $\Delta U$. Suppose the hypotheses of
[the optimal replacement rate](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md) hold for this model at $\Delta U^{z*}$ (with $\Delta U^z$ in place of $\Delta U$, and $\Delta U^z > 0$). Then

$$R = \frac{l}{\varepsilon^m}\,\frac{\Delta U^z}{w}\Big[\frac{1}{U'(c^e)} - \frac{1}{U'(c^u)}\Big] + \Big[1 - \frac{\varepsilon^M}{\varepsilon^m}\Big]\frac{1}{1 + \varepsilon^f}\Big[\frac{\Delta U^z}{\phi\,w} + (1 + \varepsilon^f)\,R - \frac{\eta}{1 - \eta}\,\tau(\theta)\Big].$$

## Proof

Here $V(c) = U(c) - z$, strictly increasing with $V'(c^u) = U'(c^u)$, and the constant $-z$ in social welfare does not affect its derivatives. The proofs of [the partial derivatives of social welfare](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md) and of [the optimal replacement rate](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md)
use the unemployed worker's utility of consumption only through a function $V$ of $c^u$, equal to $U$ in the generic model, which enters in two
places: the consumption of the employed, $c^e = C(c^u, \Delta) = U^{-1}(V(c^u) + \Delta)$ for the utility gain $\Delta$, and the term $V(c^u)$ of social
welfare. They use of $V$ only that it is strictly increasing near $c^u$ and differentiable at $c^u$ with $V'(c^u) > 0$: then $C(\cdot, \Delta)$ is strictly
increasing near $c^u$ with derivative $V'(c^u)/U'(c^e)$ at $c^u$, $C(c^u, \cdot)$ has derivative $1/U'(c^e)$, and every formula of those proofs holds with
$U'(c^u)$ replaced by $V'(c^u)$, including $1/\phi = l/U'(c^e) + (1 - l)/V'(c^u)$. [The elasticity wedge formula](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md) involves only labor
supply and tightness as functions of the utility gain, and holds unchanged.
With $V'(c^u) = U'(c^u)$ and the utility gain $\Delta U^z$, the formula of the optimal replacement rate becomes the stated one.

## Depends on

- [The generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)
- [The optimal replacement rate is the Baily–Chetty rate plus a correction](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md)

## Proof depends on

- [Partial derivatives of social welfare in the matching model](../welfare-effects-of-tightness-in-a-matching-model/partial-derivatives-of-social-welfare-in-the-matching-model.md)
- [The optimal replacement rate is the Baily–Chetty rate plus a correction](../optimal-replacement-rate-in-a-matching-model/optimal-replacement-rate-is-baily-chetty-plus-a-correction.md)
- [The elasticity wedge measures the response of tightness to unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/elasticity-wedge-measures-the-response-of-tightness.md)

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section V.B and its formula. The positivity $\Delta U^z > 0$ is stated as a hypothesis; the source allows $z$ of either sign.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section and equation locators above were read there.
