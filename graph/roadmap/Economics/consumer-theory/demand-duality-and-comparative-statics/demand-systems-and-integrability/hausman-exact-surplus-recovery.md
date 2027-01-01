# Hausman exact consumer surplus recovery

For an integrable demand for one good, the expenditure function along an indifference curve is the unique solution of an ordinary differential equation driven by Marshallian demand, so compensating variation and deadweight loss are recovered exactly.

**Setting.** Only the price $p$ of good 1 varies, other prices fixed and suppressed. Marshallian demand $x_1(p,y)$ is $C^1$ on an open set $D\subseteq(0,\infty)^2$ and comes from a unique utility-maximizing bundle for a continuous, locally nonsatiated utility, with expenditure function $e$ and indirect utility $v$. Fix $(p^0,m^0)\in D$ and $u^0=v(p^0,m^0)$.

**Theorem (Hausman 1981).** The function $\mu(p)=e(p,u^0)$ is the unique solution of

$$
\mu'(p)=x_1\bigl(p,\mu(p)\bigr),\qquad\mu(p^0)=m^0,
$$

on every interval containing $p^0$ on which $(p,\mu(p))$ stays in $D$. Hence for a change to $p^1$ the compensating variation, positive for a welfare gain, is $\mathrm{CV}=m^0-\mu(p^1)$, and the compensation that the consumer needs is its negative $\mu(p^1)-m^0$. For a unit tax $\tau=p^1-p^0$ the deadweight loss, with tax revenue counted at the compensated demand $x_1(p^1,\mu(p^1))$ and not at the uncompensated demand on which the tax is actually paid, is

$$
\mathrm{DWL}=\mu(p^1)-m^0-\tau\,x_1\bigl(p^1,\mu(p^1)\bigr)=-\mathrm{CV}-\tau\,x_1\bigl(p^1,\mu(p^1)\bigr).
$$

For linear demand $x_1=\alpha p+\delta y+\gamma$ with $\delta\ne0$, the solution is $\mu(p)=c\,e^{\delta p}-\delta^{-1}\bigl(\alpha p+\alpha/\delta+\gamma\bigr)$, with $c$ fixed by $\mu(p^0)=m^0$.

## Depends on

- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)
- [Indirect utility function](../../compensating-variation/indirect-utility.md)
- [Compensating variation of a price change](../../compensating-variation/compensating-variation.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Roy's identity](../../duality-of-expenditure-and-indirect-utility/roy-s-identity.md)
- [Expenditure at the indirect utility level equals wealth](../../duality-of-expenditure-and-indirect-utility/expenditure-indirect-utility-eq.md)

## Sources

- Hausman (1981), Exact consumer's surplus and deadweight loss, American Economic Review 71.
- Nonparametric extension: [Nonparametric estimation of exact consumer surplus and deadweight loss, in Econometrics and Economic Theory in the 20th Century, Cambridge University Press](https://doi.org/10.1017/ccol0521633230.004)
