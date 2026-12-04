
# The long-run supply of capital

In the [task-based economy with dissipation shocks](task-based-economy-with-dissipation-shocks.md), let households follow the [linear saving rule](linear-saving-in-effective-wealth.md) with $g = (r - \rho)/\sigma < r$. Suppose $\rho < r < \rho + p \sigma$, so that $0 < g < p$. Then aggregate capital is

$$K = \frac{\bar w}{r}\, \frac{g}{p - g},$$

and capital relative to the wage bill is

$$k^s(r) = \frac{K}{\bar w} = \frac{1 - \rho/r}{p \sigma + \rho - r}.$$

The function $k^s$ is continuous and strictly increasing on $(\rho, \rho + p\sigma)$, from $0$ to $\infty$. At such an $r$, the net capital share is $r k^s/(r k^s + 1) = (r - \rho)/(p \sigma)$.

## Depends on

- [Linear saving in effective wealth](linear-saving-in-effective-wealth.md)

## Proof depends on

- [Linear saving in effective wealth](linear-saving-in-effective-wealth.md): $a_{z,t} = (w_z/r)(e^{g t} - 1)$.

Since $g < p$,

$$\int_0^\infty (e^{g t} - 1)\, p e^{-p t}\, dt = p/(p - g) - 1 = g/(p - g).$$

Summing over types with weights $\ell_z$ gives $K = (\bar w/r)\, g/(p - g)$. Substituting $g = (r - \rho)/\sigma$,

$$k^s(r) = \frac{(r - \rho)/\sigma}{r\,(p - (r - \rho)/\sigma)} = \frac{r - \rho}{r\, (p\sigma + \rho - r)}.$$

Both factors $1 - \rho/r$ and $1/(p\sigma + \rho - r)$ are positive and strictly increasing on the interval, with $1 - \rho/r \to 0$ as $r \to \rho$ and $1/(p\sigma + \rho - r) \to \infty$ as $r \to \rho + p\sigma$. Finally $r k^s = (r - \rho)/(p\sigma + \rho - r)$, so $r k^s/(r k^s + 1) = (r - \rho)/(p\sigma)$.

## Sources
- B. Moll, L. Rachel and P. Restrepo, "Uneven growth: automation's impact on income and wealth inequality", *Econometrica* 90(6):2645–2683, 2022, <https://doi.org/10.3982/ECTA19417> (version read: the published article in UCL Discovery, <https://discovery.ucl.ac.uk/id/eprint/10160452/>): Section 2.2, the capital supply equation (6), and the expression of the net capital share in Proposition 1. The source obtains (6) from the law of motion of aggregate capital; this page integrates over the stationary distribution of time since the last shock.
