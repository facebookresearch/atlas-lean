# Lee trimming bounds for treatment effects under sample selection

When outcomes are observed only for selected units and treatment can only increase selection, trimming the treated outcome distribution by the excess selection share gives sharp bounds on the effect for always-selected units.

**Theorem (Lee bounds).** Let $D\in\{0,1\}$ be randomly assigned with $0<P(D=1)<1$, independent of $(Y(0),Y(1),S(0),S(1))$, where $S(d)\in\{0,1\}$ indicates that the outcome is observed under treatment $d$, and observed data are $(D,S,SY)$ with $S=S(D)$, $Y=Y(D)$. Assume monotonicity $S(1)\ge S(0)$, $P(S=1\mid D=0)>0$, finite selected means $\mathbb E[|Y|\mid D=d,S=1]<\infty$ for $d=0,1$, and that $Y$ given $D=1,S=1$ has a continuous distribution. Let $p=\frac{P(S=1\mid D=1)-P(S=1\mid D=0)}{P(S=1\mid D=1)}$, let $y_q$ be the $q$-quantile of $Y$ given $D=1,S=1$ for $q\in(0,1)$, and set $y_0=-\infty$, $y_1=+\infty$, so that $p=0$ means no trimming. Then the average effect for always-selected units, $\Delta=\mathbb E[Y(1)-Y(0)\mid S(0)=S(1)=1]$, satisfies

$$
\mathbb E[Y\mid D=1,S=1,Y\le y_{1-p}]-\mathbb E[Y\mid D=0,S=1]\ \le\ \Delta\ \le\ \mathbb E[Y\mid D=1,S=1,Y\ge y_{p}]-\mathbb E[Y\mid D=0,S=1],
$$

and the bounds are sharp. For outcomes with atoms, the same bounds hold when a quantile atom is split by randomized trimming.

## Expansion

Under random assignment and monotonicity, the selected controls are exactly always-selected units, while the selected treated are a mixture of always-selected units with weight $1-p$ and units selected only under treatment with weight $p$; the extreme means of the always-selected component are attained by trimming the upper or lower $p$ fraction. A good expansion adds pages for the mixture decomposition of the selected treated, the trimming bounds for mixtures with known weight, and sharpness.

## Depends on

- [Sharpness of the no-assumption bounds](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sharp.md)
- [Selection bias](../../../../Probability/causal-inference/selection-bias/selection-bias.md)

## Proof depends on

- [Sharpness of the no-assumption bounds](../../../../Probability/nonparametric-survival/potential-outcomes-and-causal-identification/manski-treatment-bounds/bounds-sharp.md)

## Sources

- D. S. Lee, *Training, wages, and sample selection: estimating sharp bounds on treatment effects*, The Review of Economic Studies 76(3):1071-1102, 2009. Proposition 1 (sharp trimming bounds). <https://doi.org/10.1111/j.1467-937X.2009.00536.x>
