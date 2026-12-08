# Generalized social marginal welfare weights and desirable tax reforms

Consider a continuum of individuals $i$ of total measure one, with $\int \cdot\, di$ the integral over this population. Individual $i$
has the utility $u_i(c, z) = u\big(c - v(z; x_i^u, x_i^b)\big)$ of disposable income $c$ and earnings $z \ge 0$, where $x_i^u$ and $x_i^b$ are sets of
characteristics and the functions $u$ (increasing and concave) and $v$ (increasing and convex in $z$) are common to all individuals; facing an income tax $T$, individual $i$
chooses earnings $z_i(T)$ maximizing $u_i(z - T(z), z)$, and consumes $c_i = z_i(T) - T(z_i(T))$.

- A *generalized social marginal welfare weight* on individual $i$ is $g_i = g(c_i, z_i; x_i^s, x_i^b)$ for a
  function $g$, where $x_i^s$ are characteristics that affect only the weight and $x_i^b$ are characteristics
  that also affect utility. The weights are defined only up to a positive multiplicative constant.
- For a direction $\Delta T$, the small reform $T + \varepsilon\,\Delta T$ is *budget neutral* if

    $$\lim_{\varepsilon \to 0} \frac{1}{\varepsilon}\Big\{\int \big[T(z_i(T + \varepsilon\Delta T)) + \varepsilon\,\Delta T(z_i(T + \varepsilon\Delta T))\big]\,di - \int T(z_i(T))\,di\Big\} = 0,$$

    where $\varepsilon$ tends to $0$ from both sides.

- A budget-neutral small reform in direction $\Delta T$ is *desirable* if $\int g_i\, \Delta T(z_i)\, di < 0$,
  with $z_i = z_i(T)$ and $g_i$ evaluated at $(z_i - T(z_i), z_i, x_i^s, x_i^b)$.
- $T$ is a *local optimum* if no budget-neutral small reform around $T$ is desirable.

By the envelope theorem the reform changes individual $i$'s utility to first order by $-\varepsilon\,
u_{c}^i\,\Delta T(z_i)$, so $\Delta T(z_i)$ is the money-metric first-order loss of $i$; the generalized weights
replace the marginal social utilities of a welfarist objective in aggregating these losses.

## Depends on

None: the definitions on this page use no other page.

## Proof depends on

None: a definition has no proof.

## Sources

- Emmanuel Saez and Stefanie Stantcheva, "Generalized Social Marginal Welfare Weights for Optimal Tax Theory", *American Economic Review* 106(1) (2016), 24–45, <https://doi.org/10.1257/aer.20141362>, Section I: Definition 1 (generalized weights), Definition 2 (budget-neutral reform) and Definition 3
  (desirability criterion), and the definition of a local optimum before Proposition 1.
