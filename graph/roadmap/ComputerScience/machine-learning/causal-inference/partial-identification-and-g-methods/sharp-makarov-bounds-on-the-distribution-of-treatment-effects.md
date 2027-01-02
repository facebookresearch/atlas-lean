# Sharp Makarov bounds on the distribution of treatment effects

With the two marginal outcome laws fixed and their coupling unknown, the distribution function of the individual treatment effect lies between explicit Makarov bounds, which are the pointwise infimum and supremum over couplings.

**Theorem (Makarov bounds).** Let $Y(1)$ and $Y(0)$ be real random variables with distribution functions $F_1$ and $F_0$, let $F_0(t-)=P(Y(0)<t)$ denote the left limit, and let $\Delta=Y(1)-Y(0)$ with distribution function $F_\Delta$. For every $\delta\in\mathbb R$ and every joint law with these marginals,

$$
\max\Big\{\sup_{y}\big(F_1(y)-F_0((y-\delta)-)\big),\,0\Big\}\ \le\ F_\Delta(\delta)\ \le\ 1+\min\Big\{\inf_{y}\big(F_1(y)-F_0(y-\delta)\big),\,0\Big\}.
$$

For each fixed $\delta$, the left side is the infimum and the right side the supremum of $F_\Delta(\delta)$ over all couplings of $F_1$ and $F_0$; these extrema need not be attained (for two uniform marginals on $[0,1]$ the lower bound at $\delta=0$ is $0$, approached by small circular shifts but not attained). In a randomized experiment with $0<P(D=1)<1$, $D$ independent of $(Y(0),Y(1))$ and observed outcome $Y=DY(1)+(1-D)Y(0)$, the marginals are identified from the two arms, so these are the sharp bounds on the distribution of treatment effects.

## Expansion

For any coupling, $\{Y(1)\le y\}\cap\{Y(0)\ge y-\delta\}\subseteq\{\Delta\le\delta\}$, and the Fréchet lower bound $P(A\cap B)\ge P(A)+P(B)-1$ gives $F_1(y)-F_0((y-\delta)-)$; symmetrically $\{Y(1)>y\}\cap\{Y(0)\le y-\delta\}\subseteq\{\Delta>\delta\}$ gives the upper bound with $F_0(y-\delta)$. With identical point masses at $0$ and $\delta=0$, the left limit makes the lower bound $1$, as it must be. Sharpness uses couplings that are comonotone or countermonotone on either side of an optimizing threshold. A good expansion adds pages for Fréchet–Hoeffding bounds, the two event inclusions and the extremal couplings.

## Depends on

- [Sharpness of the no-assumption bounds](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sharp.md)

## Proof depends on

- [Sharpness of the no-assumption bounds](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sharp.md)

## Sources

- Y. Fan, S. S. Park, *Sharp bounds on the distribution of treatment effects and their statistical inference*, Econometric Theory 26(3):931-951, 2010. Section 2 (sharp bounds).
- G. D. Makarov, *Estimates for the distribution function of a sum of two random variables when the marginal distributions are fixed*, Theory of Probability and Its Applications 26(4):803-806, 1982. Main theorem. <https://doi.org/10.1137/1126086>
