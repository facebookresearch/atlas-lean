# Quah-Strulovici interval dominance order theorem

Interval dominance is exactly the condition under which the maximizers of one function over every interval lie above those of another in the strong set order. It thus characterizes monotone comparative statics on intervals, generalizing the single crossing characterization.

**Setting.** Let $X\subseteq\mathbb{R}$ and $f,g:X\to\mathbb{R}$. For $x'\le x''$ in $X$ let $Y=[x',x'']$ (relative to $X$) and $\operatorname{argmax}_Y h=\{y\in Y: h(y)\ge h(z)\ \forall z\in Y\}$. The strong set order comparison is taken to hold trivially when either set is empty. For the converse direction assume $g$ attains its maximum on every nonempty relative closed interval $[x',x'']$ with endpoints in $X$.

**Theorem (Quah and Strulovici 2009).** $g\succeq_I f$ if and only if for every such interval $Y$

$$
\operatorname{argmax}_{Y} g\ \ge_{SSO}\ \operatorname{argmax}_{Y} f .
$$

Consequently, if $\{f(\cdot,t)\}$ is IDO-ordered, $\operatorname{argmax}_Y f(\cdot,t)$ is nondecreasing in $t$ in the strong set order for every interval $Y$.

## Expansion

- Necessity: apply the argmax condition to two-point-dominated intervals $[x',x'']$ where $x''$ maximizes $f$, deducing both clauses of interval dominance.
- Sufficiency: given $a\in\operatorname{argmax}_Yf$ and $b\in\operatorname{argmax}_Yg$ with $b<a$, apply interval dominance on $[b,a]$, where $a$ maximizes $f$, to get $g(a)\ge g(b)$, so $a\in\operatorname{argmax}_Yg$.
- Show $b\in\operatorname{argmax}_Yf$ by the strict clause: otherwise $f(a)>f(b)$ forces $g(a)>g(b)$, contradicting optimality of $b$.

## Depends on

- [Interval dominance order](interval-dominance-order.md)

## Proof depends on

- [Interval dominance order](interval-dominance-order.md)

## Sources

- Quah and Strulovici (2009), Comparative statics, informativeness, and the interval dominance order, Econometrica 77, 1949–1992.
- [Related record: Monotone Comparative Statics: A Geometric Approach (2004 working paper record)](https://doi.org/10.2139/ssrn.604862)
- [Quah and Strulovici (2012), Aggregating the Single Crossing Property, Econometrica 80, 2333–2348 (follow-up by the same authors)](https://doi.org/10.3982/ecta9869)
