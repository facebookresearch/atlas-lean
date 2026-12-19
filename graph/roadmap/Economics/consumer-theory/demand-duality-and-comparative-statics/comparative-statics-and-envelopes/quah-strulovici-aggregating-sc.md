# Quah-Strulovici aggregation of single crossing

Positive combinations of single crossing functions need not be single crossing. Quah and Strulovici show that every positive combination of two single crossing functions is single crossing exactly when the pair satisfies signed-ratio monotonicity.

**Setting.** Let $S$ be a totally ordered set. A function $\phi:S\to\mathbb{R}$ is single crossing if for $s'<s''$, $\phi(s')\ge 0$ implies $\phi(s'')\ge 0$ and $\phi(s')>0$ implies $\phi(s'')>0$. Single crossing functions $f,g$ satisfy signed-ratio monotonicity if for all $s'<s''$:

- if $g(s')<0<f(s')$ then $-g(s')/f(s')\ge -g(s'')/f(s'')$;
- if $f(s')<0<g(s')$ then $-f(s')/g(s')\ge -f(s'')/g(s'')$.

The ratios are well defined because $f(s')>0$ forces $f(s'')>0$, and likewise for $g$.

**Theorem (Quah and Strulovici 2012).** For single crossing $f,g$, the function $\alpha f+\beta g$ is single crossing for all $\alpha,\beta>0$ if and only if $f$ and $g$ satisfy signed-ratio monotonicity.

## Expansion

- Normalize to $f+\lambda g$ with $\lambda=\beta/\alpha>0$; single crossing can only fail at points where $f$ and $g$ have opposite signs.
- If $g(s')<0<f(s')$, then $f+\lambda g\ge 0$ at $s'$ iff $\lambda\le -f(s')/g(s')$; signed-ratio monotonicity says this threshold does not shrink at $s''$.
- Necessity: a violation of either inequality gives a $\lambda$ strictly between the two thresholds for which $f+\lambda g$ crosses from nonnegative to negative.

## Depends on

- [Interval dominance order](interval-dominance-order.md)

## Proof depends on

None.

## Sources

- [Quah and Strulovici (2012), Aggregating the Single Crossing Property, Econometrica 80, 2333–2348](https://doi.org/10.3982/ecta9869)
