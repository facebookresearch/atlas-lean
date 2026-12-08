# The standard matching model with surplus-sharing wages

The *standard model* is the [generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)
with the linear production function $y(n) = n$ and the wage mechanism given by surplus sharing with worker bargaining power
$\beta \in (0, 1)$:

$$w(\theta, \Delta U) = 1 - \frac{1 - \beta}{\beta}\,\Delta U,$$

restricted to utility gains $\Delta U < \beta/(1 - \beta)$, so that the wage is positive. (The worker's surplus from a match is $\Delta U$ and
the firm's is $1 - w$; the wage gives the worker the share $\beta$ of the total surplus $1 - w + \Delta U$.)

Because $y' \equiv 1$, the labor-demand equation $y'\big(l/(1 + \tau(\theta))\big) = (1 + \tau(\theta))\,w$ of the generic model holds, for every
$l$, exactly when $(1 + \tau(\theta))\,w = 1$, and for no $l$ otherwise: labor demand is perfectly elastic. With the wage above, this
condition reads

$$\frac{\tau(\theta)}{1 + \tau(\theta)} = \frac{1 - \beta}{\beta}\,\Delta U,$$

and in this model the equilibrium tightness $\theta(\Delta U)$ is a $\theta$ satisfying it, employment being $l = l^s(\theta(\Delta U), \Delta U)$. Since $\tau$
is increasing and $x \mapsto x/(1 + x)$ is increasing on $[0, \infty)$, there is at most one such $\theta$; this page does not assume that one exists.

## Depends on

- [The generic matching model with unemployment insurance](../optimal-unemployment-insurance-in-a-matching-model/generic-matching-model-with-unemployment-insurance.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Camille Landais, Pascal Michaillat and Emmanuel Saez, "A Macroeconomic Approach to Optimal Unemployment Insurance: Theory", *American Economic Journal: Economic Policy* 10(2) (2018), 152–181, <https://doi.org/10.1257/pol.20150088>, Section IV.A: the production function, the bargaining power $\beta$, the surplus-sharing wage and footnote 4
  ($\beta/(1 - \beta) > \Delta U$), and the labor demand (27). The source calls the labor demand perfectly elastic; this page states the
  resulting equilibrium condition explicitly. That $\tau$ is increasing is stated in Section I.B of the source.
  Source version: the authors' accepted version ("Article (Accepted version)", refereed), London School of Economics Research Online eprint 88304, <https://eprints.lse.ac.uk/88304/>; the section, definition, proposition and equation locators above were read there.
