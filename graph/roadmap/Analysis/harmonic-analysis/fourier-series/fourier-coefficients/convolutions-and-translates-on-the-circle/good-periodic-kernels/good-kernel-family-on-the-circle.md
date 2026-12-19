# Good kernel family on the circle

For each $\varepsilon>0$ let $K_\varepsilon$ be a $2\pi$-periodic kernel integrable over one period. The family is called **good** if the following three conditions hold:

1. At every scale, $\displaystyle \frac1{2\pi}\int_{-\pi}^{\pi}K_\varepsilon(t)\,dt=1$.
2. A finite constant $M$ bounds $\displaystyle \frac1{2\pi}\int_{-\pi}^{\pi}|K_\varepsilon(t)|\,dt$ for all $\varepsilon>0$.
3. For each fixed $\delta>0$, $\displaystyle \lim_{\varepsilon\downarrow0}\int_{\delta<|t|\le\pi}|K_\varepsilon(t)|\,dt=0$.

Only the first integral uses the kernel itself rather than its absolute value; nonnegativity is not required.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../t.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§2.14, Definition 2.72, p. 61](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=64).
