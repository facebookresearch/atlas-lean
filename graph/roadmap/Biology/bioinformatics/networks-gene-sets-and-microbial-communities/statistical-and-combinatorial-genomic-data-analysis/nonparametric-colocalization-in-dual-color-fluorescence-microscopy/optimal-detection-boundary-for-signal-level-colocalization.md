# Optimal detection boundary for signal-level colocalization

Let $(X_i,Y_i)$, $i = 1,\dots,n$, be i.i.d. pixel intensity pairs from a joint distribution $F$ with marginals $F_X, F_Y$. The page assumes continuous marginal distributions and a fixed test level $0<\alpha<1$. In defining $T$ and taking suprema involving it, consider only thresholds with $V>0$. **No colocalization** is $H_0: F(x,y) = F_X(x)F_Y(y)$ for all $x,y$. **Colocalization** is $H_1$: there exist signal thresholds $\eta_X,\eta_Y$ such that the conditional law $F_{\eta_X,\eta_Y}$ of $(X,Y)$ given $X>\eta_X$, $Y>\eta_Y$ is positively quadrant dependent, i.e. $F_{\eta_X,\eta_Y}(x,y)\ge F_{\eta_X}(x)F_{\eta_Y}(y)$ for all $x,y$, with strict inequality somewhere.

For independent copies $(X,Y), (\tilde X,\tilde Y)\sim F$ define the conditional Kendall concordance

$$T(\eta_X,\eta_Y) = \mathbb{P}\{(X-\tilde X)(Y-\tilde Y)>0\mid \cdot\} - \mathbb{P}\{(X-\tilde X)(Y-\tilde Y)<0\mid\cdot\},$$

conditioning on $X,\tilde X>\eta_X$ and $Y,\tilde Y>\eta_Y$, and the signal mass $V(\eta_X,\eta_Y) = 1 + F(\eta_X,\eta_Y) - F_X(\eta_X) - F_Y(\eta_Y) = \mathbb{P}(X>\eta_X, Y>\eta_Y)$.

**Theorem.** Let $\Delta$ reject $H_0$ when the [maximal thresholded Kendall tau statistic](maximal-thresholded-kendall-tau-colocalization-statistic.md) $\tau^*$ exceeds its null $(1-\alpha)$-quantile.

1. *(Consistency.)* Fix $\delta\in(0,1/2)$ and let $S_\delta$ be the set of thresholds $(\eta_X,\eta_Y)$ with $T(\eta_X,\eta_Y)>0$, $F_X(\eta_X)\ge 1/2+\delta$ and $F_Y(\eta_Y)\ge 1/2+\delta$. The positive-concordance restriction and fixed margin are additional hypotheses of this page, not conditions printed in Theorem 1(3). If $\displaystyle\sup_{(\eta_X,\eta_Y)\in S_\delta} V(\eta_X,\eta_Y)\,T^2(\eta_X,\eta_Y) \gg \frac{\log\log n}{n}$, then $\Delta$ rejects $H_0$ with probability tending to one.
2. *(Optimality.)* There is a constant $c>0$ such that every level-$\alpha$ test has an alternative $F$ with $\sup V\,T^2\ge c\,\frac{\log\log n}{n}$ under which it accepts $H_0$ with probability at least $1-\alpha-o(1)$.

Both bounds involve the scale $\log\log n/n$. The consistency condition uses $\sup_{S_\delta}VT^2$; the lower bound in item 2 uses the supremum over all thresholds with positive signal mass.

## Remarks

The source's claims beyond the statement above. Wang et al., arXiv:1710.00965v1, Section III-A, before Theorem 1: under the null hypothesis $H_0$ one has $T(\eta_X,\eta_Y)=0$ for all $\eta_X,\eta_Y$, while if the alternative $H_1$ holds then $\sup_{\eta_X,\eta_Y}T(\eta_X,\eta_Y)>0$. Theorem 1, condition (3): $\sup_{\eta_X,\eta_Y}V(\eta_X,\eta_Y)\cdot T^2(\eta_X,\eta_Y)\gg {\log\log n\over n}$. After condition (4): when $H_0$ holds, $H_0$ is accepted with a probability that tends to $1-\alpha$.

## Sources

- Shulei Wang, Ellen T. Arena, Kevin W. Eliceiri and Ming Yuan, "Automated and Robust Quantification of Colocalization in Dual-Color Fluorescence Microscopy: A Nonparametric Statistical Approach", *IEEE Transactions on Image Processing* 27 (2018), 622–636, <https://doi.org/10.1109/tip.2017.2763821>. Preprint version: arXiv:1710.00965 (2017), Section 3, Theorem 1 (proof via Lemmas 1–2 in the appendix), <https://doi.org/10.48550/arXiv.1710.00965>.
