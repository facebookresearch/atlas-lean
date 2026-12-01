# Local optimal tax criterion

Let $T$ be a local optimum for [generalized social marginal welfare weights](generalized-weights-and-desirable-tax-reforms.md)
$g_i$. Then for every direction $\Delta T$ such that the small reform $T + \varepsilon\,\Delta T$ is budget neutral
and $\int g_i\, \Delta T(z_i)\, di$ is finite,

$$\int g_i\, \Delta T(z_i)\, di = 0,$$

with $z_i = z_i(T)$ and $g_i$ evaluated at $(z_i - T(z_i), z_i, x_i^s, x_i^b)$.

Proof: the limit defining budget neutrality is taken from both sides, so the reform in direction $-\Delta T$ is
budget neutral as well. Neither reform is desirable at a local optimum, so $\int g_i\,\Delta T(z_i)\,di \ge 0$
and $\int g_i\,(-\Delta T(z_i))\,di \ge 0$.

## Depends on

- [Generalized social marginal welfare weights and desirable tax reforms](generalized-weights-and-desirable-tax-reforms.md)

## Proof depends on

None beyond the definitions it depends on; the proof is given on this page.

## Sources

- Emmanuel Saez and Stefanie Stantcheva, "Generalized Social Marginal Welfare Weights for Optimal Tax Theory", *American Economic Review* 106(1) (2016), 24–45, <https://doi.org/10.1257/aer.20141362>, Section I, Proposition 1 and the remark before it.
