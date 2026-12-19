# Feldstein taxable-income elasticity as sufficient statistic

When every behavioral response to the income tax is a private cost of reducing taxable income, the marginal deadweight loss of the tax depends only on the tax rate, taxable income and its elasticity, whatever the mix of hours, avoidance and compensation margins.

**Setting.** A taxpayer chooses taxable income $z\ge0$ through any combination of margins, all summarized by a private cost $\varphi(z)$ with $\varphi$ twice continuously differentiable, $\varphi^{\prime\prime}>0$, and utility $c-\varphi(z)$ with $c=(1-t)z$, for a linear tax rate $t\in[0,1)$. The optimum $z(t)$ solves $\varphi^{\prime}(z)=1-t$ and is assumed interior. The elasticity of taxable income with respect to the net-of-tax rate is

$$
e(t)=\frac{1-t}{z(t)}\,\frac{dz}{d(1-t)},
$$

with $z(t)>0$. The deadweight loss is the utility loss at $t$ relative to $t=0$ net of revenue $tz(t)$, measured in consumption units.

**Theorem (Feldstein 1999).** The deadweight loss $D(t)$ is continuously differentiable with

$$
D^{\prime}(t)=\frac{t}{1-t}\,e(t)\,z(t).
$$

If $e(t)\equiv e$ is constant, then as $t\to0$

$$
D(t)=\frac12\,\frac{t^2}{1-t}\,e\,z(t)+O(t^3).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Feldstein (1999), Tax avoidance and the deadweight loss of the income tax, Review of Economics and Statistics: [doi:10.1162/003465399558391](https://doi.org/10.1162/003465399558391)
