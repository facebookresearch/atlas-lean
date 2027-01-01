# Varian's recoverability bounds on indifference sets

For finitely many choices consistent with GARP, the upper contour set of any strictly positive reference bundle under every continuous, strictly increasing, concave rationalizing utility contains the monotone convex hull of the bundles revealed preferred to it and avoids the bundles revealed worse.

**Setting.** Let $(p^t,x^t)_{t=1}^T$ be data as in the companion definition. A utility $u:\mathbb{R}^n_+\to\mathbb{R}$ *rationalizes* the data if $u(x^t)\ge u(x)$ whenever $p^t\cdot x\le p^t\cdot x^t$. Consider continuous, strictly increasing, concave rationalizing utilities. For a bundle $x^0\in\mathbb{R}^n_{++}$ let $S(x^0)$ be the set of $p^0\in\mathbb{R}^n_{++}$ for which the augmented data with $(p^0,x^0)$ satisfy GARP, and define

- $RP(x^0)$: observed bundles $x^t$ with $x^t\,R\,x^0$ in the augmented data for every $p^0\in S(x^0)$;
- $\operatorname{MCH}(x^0)=\operatorname{conv}RP(x^0)+\mathbb{R}^n_+$;
- $RW(x^0)$: bundles $x$ for which there are $s,t$ with $x^0\ge x^s$, $x^s\,R\,x^t$ and $p^t\cdot x<p^t\cdot x^t$.

**Theorem (Varian 1982).** For every continuous, strictly increasing, concave $u$ rationalizing the data,

$$
\operatorname{MCH}(x^0)\subseteq\{x\in\mathbb{R}^n_+:u(x)\ge u(x^0)\}\subseteq\mathbb{R}^n_+\setminus RW(x^0).
$$

If the data violate GARP, no such $u$ exists (Afriat) and the statement is vacuous.

## Depends on

- [Revealed preference relations and GARP](revealed-preference-relations.md)

## Proof depends on

- [Revealed preference relations and GARP](revealed-preference-relations.md)

## Sources

- [Varian (1982), The nonparametric approach to demand analysis, Econometrica 50](https://doi.org/10.2307/1912771)
