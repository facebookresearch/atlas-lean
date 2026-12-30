# Uniform estimate $\mathrm{Ai}(D+r/\sqrt D)=\frac{D^{-1/4}}{2\sqrt\pi}e^{-2D^{3/2}/3-r}\bigl(1+O(D^{-3/2}(1+r^2))\bigr)$ for $D\ge1$, $r\ge0$

Let $\mathrm{Ai}$ be the Airy function normalized as on the real-axis estimates page. There is an absolute constant $C$ such that for all real $D\ge1$ and $r\ge0$,

$$\Bigl|2\sqrt\pi\,D^{1/4}e^{2D^{3/2}/3+r}\,\mathrm{Ai}\bigl(D+r/\sqrt D\bigr)-1\Bigr|\le C\,D^{-3/2}(1+r^2).$$

## Depends on

- [Real-axis estimates for the Airy functions](airy-real-axis-estimates.md): the normalization and the positive-ray asymptotics.

## Proof depends on

- [Continuous maps on a compact space are bounded](../../../Topology/function-spaces/continuous-functions-on-compact-spaces/continuous-maps-on-a-compact-space-are-bounded.md): for the bounded range of arguments below the asymptotic threshold.
- $0\le(1+\varepsilon)^{3/2}-1-\tfrac32\varepsilon\le\tfrac38\varepsilon^2$ for $\varepsilon\ge0$ (plain text).
- $|(1+\varepsilon)^{-1/4}-1|\le\varepsilon/4$ for $\varepsilon\ge0$ (plain text).
- $|e^{-y}-1|\le y$ for $y\ge0$ (plain text).

## Expansion

- Formalize the uniform Airy estimate near a large argument.

## Sources

- The result is derived here.
