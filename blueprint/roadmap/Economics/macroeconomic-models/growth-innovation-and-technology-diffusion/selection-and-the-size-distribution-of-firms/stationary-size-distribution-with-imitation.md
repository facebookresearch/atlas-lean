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

*Proof.*

- *The characteristic function.* $P_\varepsilon$ is strictly convex, since $P_\varepsilon'' = \sigma^2 + \varepsilon\delta^2e^{-\delta z} > 0$, and tends to $\infty$ as $z \to \pm\infty$ when $\varepsilon > 0$. So $P_\varepsilon(z) = \eta$ has
    exactly one solution exactly when $\eta$ equals the minimum value $m(\varepsilon)$ of $P_\varepsilon$, and the solution is then the minimizer.

- *Existence and uniqueness of $\varepsilon_A$.* $m$ is continuous and strictly increasing in $\varepsilon$, with $m(0) = -\mu^2/(2\sigma^2) \le 0$. Also $m(\varepsilon) \to \infty$ as
    $\varepsilon \to \infty$: given $K$, pick $z_0$ with $\mu z + \sigma^2z^2/2 \ge K$ for $z \ge z_0$; on $z \le z_0$,

    $$P_\varepsilon(z) \ge \min_y\bigl(\mu y + \tfrac12\sigma^2y^2\bigr) + \varepsilon e^{-\delta z_0} .$$

    If $m(0) < \eta$ there is a unique $\varepsilon_A > 0$ with $m(\varepsilon_A) = \eta$. The remaining case $m(0) = \eta$ forces $\mu = \eta = 0$, which $\mu < \delta\eta$ excludes.

- *The root.* At the minimizer $z$, $P_{\varepsilon_A}'(z) = 0$ gives $\varepsilon_Ae^{-\delta z} = (\mu + \sigma^2z)/\delta$, and then $P_{\varepsilon_A}(z) = \eta$ reads

    $$\tfrac12\sigma^2z^2 + \Bigl(\mu + \frac{\sigma^2}{\delta}\Bigr)z + \frac\mu\delta - \eta = 0 .$$

    Since $\varepsilon_Ae^{-\delta z} \ge 0$ requires $\mu + \sigma^2z \ge 0$, the root is the larger one, which is the formula for $\zeta$.

- *Sign of $\zeta$.* If $\mu/\sigma^2 + 1/\delta \le 0$, then $\mu < 0 \le \delta\eta$ and $\zeta > 0$. Otherwise $\zeta > 0$ if and only if the square root exceeds $\mu/\sigma^2 + 1/\delta$, and squaring
    shows this is equivalent to $2\eta/\sigma^2 > 2\mu/(\sigma^2\delta)$, that is, $\mu < \delta\eta$.

- *$\varepsilon_A > \eta$.* $P_{\varepsilon_A}(0) = \varepsilon_A$, and since $\zeta \ne 0$ is the unique minimizer, $P_{\varepsilon_A}(0) > P_{\varepsilon_A}(\zeta) = \eta$.
- *Part 2.* Write $x = s - b$ and, for a function $g$ of $x$,

    $$Lg = -\mu g' + \tfrac12\sigma^2g'' + \varepsilon_Ag(\cdot + \delta) - \eta g .$$

    For $g = e^{-zx}$, $Lg = (P_{\varepsilon_A}(z) - \eta)e^{-zx}$. Differentiating in $z$, for $g = xe^{-zx}$,

    $$Lg = (P_{\varepsilon_A}(z) - \eta)xe^{-zx} - P_{\varepsilon_A}'(z)e^{-zx} .$$

    Both terms vanish at $z = \zeta$, so $f = \zeta^2xe^{-\zeta x}$ solves the equation, $f(b) = 0$, and $\int_0^\infty\zeta^2xe^{-\zeta x}dx = 1$.

- *Part 3.* $\int_0^\infty e^{b+x}\zeta^2xe^{-\zeta x}dx$ is finite if and only if $\zeta > 1$. $\square$

The source states Lemma 2 without a separate proof, noting that (24) can be derived by minimizing the right-hand side of the characteristic
equation and that $\mu < \delta\eta$ is necessary and sufficient for $\zeta > 0$; the proof here is this page's own completion of that argument. The source calls this the
stationary density solving the equation with $f(b) = 0$; uniqueness among such densities is not stated here. The source's derivation of the equation
from its model, its limit $\delta = 0$, and its discussion of convergence to this density are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, Section V.A, equations (23)–(25), Lemma 2 and the paragraph after it (printed pp.1124–1125).
