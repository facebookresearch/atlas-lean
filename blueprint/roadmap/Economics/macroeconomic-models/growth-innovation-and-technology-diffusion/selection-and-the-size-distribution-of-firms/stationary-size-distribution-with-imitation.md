# Stationary size distribution with imitation

Let $\mu \in \mathbb R$, $\sigma > 0$, $\delta > 0$, $\eta \ge 0$ and $b \in \mathbb R$. In the source's model with imperfect imitation, a stationary density $f$ of log size $s$
over $(b, \infty)$ satisfies, for all $s > b$, the source's equation (23),

$$\eta f(s) = -\mu f'(s) + \tfrac12\sigma^2f''(s) + \varepsilon_Af(s + \delta),$$

where $\varepsilon_A$ is the rate at which new firms attempt to enter, relative to the number of existing firms. For $\varepsilon \ge 0$ let

$$P_\varepsilon(z) = \mu z + \tfrac12\sigma^2z^2 + \varepsilon e^{-\delta z} .$$

**Lemma 2.** Suppose $\mu < \delta\eta$. Then:

1. There is exactly one $\varepsilon_A \ge 0$ for which the characteristic equation $P_{\varepsilon_A}(z) = \eta$ has exactly one real solution. For it, $\varepsilon_A > \eta$, and the
    solution is $z = \zeta$ with

    $$\zeta = -\Bigl(\frac{\mu}{\sigma^2} + \frac1\delta\Bigr) + \sqrt{\Bigl(\frac{\mu}{\sigma^2}\Bigr)^2 + \frac{1}{\delta^2} + \frac{\eta}{\sigma^2/2}} > 0 .$$

2. With this $\varepsilon_A$, the gamma density $f(s) = \zeta^2(s - b)e^{-\zeta(s-b)}$ on $(b, \infty)$ solves the equation above with $f(b) = 0$.
3. The mean of $e^s$ under $f$ is finite if and only if $\zeta > 1$.

Conversely, $\zeta > 0$ in the formula above if and only if $\mu < \delta\eta$.

The source states Lemma 2 without a separate proof, noting that (24) can be derived by minimizing the right-hand side of the characteristic
equation and that $\mu < \delta\eta$ is necessary and sufficient for $\zeta > 0$. The source calls this the
stationary density solving the equation with $f(b) = 0$; uniqueness among such densities is not stated here. The source's derivation of the equation
from its model, its limit $\delta = 0$, and its discussion of convergence to this density are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, Section V.A, equations (23)–(25), Lemma 2 and the paragraph after it (printed pp.1124–1125).
