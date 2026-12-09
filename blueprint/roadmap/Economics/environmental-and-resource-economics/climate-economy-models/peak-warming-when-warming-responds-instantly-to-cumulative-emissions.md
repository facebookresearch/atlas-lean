# Peak warming when warming responds instantly to cumulative emissions

Consider the variant of the [cumulative-emissions climate–economy model](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md) without the warming delay. Warming is $T = \zeta S$, so the state is $(S, \hat k)$, output per effective worker is

$$
\hat q(\hat k, E, S) = f(\hat k)\, \exp\!\Big(-\frac{\gamma}{2}\zeta^2 S^2 + \phi E - \frac{\varphi}{2}E^2\Big),
$$

and $\dot S = E$ and $\dot{\hat k} = \hat q - \hat c - (\delta + n + g)\hat k$. With $r = \rho - n + (\eta - 1)g$, the current-value Hamiltonian is

$$
H_0 = \frac{\hat c^{1-\eta}}{1-\eta} - \lambda_S E + \lambda_{\hat k}\big[\hat q(\hat k, E, S) - \hat c - (\delta + n + g)\hat k\big].
$$

On an interval, say that differentiable functions satisfy the first-order conditions if $\partial H_0/\partial \hat c = 0$, $\partial H_0/\partial E = 0$, $\dot\lambda_S = r\lambda_S + \partial H_0/\partial S$ and

$$
\dot\lambda_{\hat k} = r\lambda_{\hat k} - \partial H_0/\partial \hat k
$$

hold at every time. As on the model page, these are hypotheses here, and nothing is claimed about optimality. Let (BG) be the balanced-growth hypothesis $\dot{\hat c}/\hat c = \dot{\hat q}/\hat q = \tilde g - g$ for a constant $\tilde g$. Put

$$
a = \rho - n + (\eta - 1)\tilde g, \qquad b_0 = \frac{\gamma\zeta^2}{\varphi}, \qquad c = a\,\frac{\phi}{\varphi}.
$$

**Theorem.**

1. Under the first-order conditions, $\lambda_{\hat k} = \hat c^{-\eta}$, $\lambda_S = \hat c^{-\eta}\hat q\,(\phi - \varphi E)$, $\dot\lambda_S = r\lambda_S - \hat c^{-\eta}\hat q\,\gamma\zeta^2 S$, and

    $$
    \partial\hat q/\partial\hat k - \delta = \eta(\dot{\hat c}/\hat c + g) + \rho.
    $$

2. Under the first-order conditions and (BG), $\dot E = a(E - \phi/\varphi) + b_0 S$, so $\ddot S = a\dot S + b_0 S - c$ and $b_0 > 0$.
3. The stationary value of this equation is $S_0^\ast = c/b_0$. When $\tilde g = g$, the corresponding warming is

    $$
    T_0^\ast = \zeta S_0^\ast = \frac{[\rho - n + (\eta - 1)g]\,\phi}{\zeta\gamma}.
    $$

4. The stationary warming of the model with delay at rate $\varepsilon > 0$, given on [peak warming at the stationary point](peak-warming-at-the-stationary-point-with-linear-warming.md) as $T^\ast$, satisfies $T^\ast = \frac{\rho - n + \varepsilon}{\varepsilon}\, T_0^\ast$. So, when $T_0^\ast \neq 0$, $T^\ast/T_0^\ast \to 1$ as $\varepsilon \to \infty$.

**Proof.** *Part 1.* As on the model page, $\partial H_0/\partial\hat c = 0$ gives $\lambda_{\hat k} = \hat c^{-\eta}$. Since $\partial\hat q/\partial E = \hat q(\phi - \varphi E)$, $\partial H_0/\partial E = 0$ gives $\lambda_S$. Since $\partial\hat q/\partial S = -\gamma\zeta^2 S\hat q$, $\partial H_0/\partial S = -\hat c^{-\eta}\hat q\gamma\zeta^2 S$. The Ramsey rule follows from the costate equation for $\lambda_{\hat k}$ exactly as on the model page.

*Part 2.* Put $w = \hat c^{-\eta}\hat q > 0$ and $m = \phi - \varphi E$. Then $\lambda_S = wm$, and differentiating gives

$$
\dot\lambda_S = w[(-\eta\dot{\hat c}/\hat c + \dot{\hat q}/\hat q)m - \varphi\dot E].
$$

Comparing with part 1 and dividing by $w$ gives

$$
-\varphi\dot E = \Big(r + \eta\frac{\dot{\hat c}}{\hat c} - \frac{\dot{\hat q}}{\hat q}\Big)m - \gamma\zeta^2 S.
$$

Under (BG) the bracket equals $\rho - n + (\eta - 1)g + (\eta - 1)(\tilde g - g) = a$. Dividing by $-\varphi$ gives the formula for $\dot E$. Since $E = \dot S$, it follows that $\ddot S = a\dot S + b_0 S - c$. Finally $b_0 > 0$ because $\gamma, \zeta, \varphi > 0$.

*Part 3.* A constant solution $S$ has $\ddot S = \dot S = 0$, so $b_0 S = c$. With $\tilde g = g$,

$$
\zeta\, \frac{c}{b_0} = \zeta\cdot\frac{[\rho - n + (\eta - 1)g]\phi/\varphi}{\gamma\zeta^2/\varphi} = \frac{[\rho - n + (\eta - 1)g]\phi}{\zeta\gamma}.
$$

*Part 4.* This is a comparison of the two closed forms, since

$$
(\rho - n + \varepsilon)/\varepsilon = 1 + (\rho - n)/\varepsilon \to 1.
$$

Part 3 is the source's Appendix C, and part 4 is its Corollary 1. In the model with delay, the source states Corollary 1 as an approximation, $T^\ast \approx T_0^\ast$, and derives $T_0^\ast$ exactly in the model without delay. Here the damage factor carries the $\gamma/2$ of the source's equation (7), which gives (29). By [solutions of the cumulative-emissions equation](solutions-of-the-cumulative-emissions-equation-and-the-stable-transition.md), applied with $b = b_0$, the bounded solutions of part 2 converge to $S_0^\ast$.

## Depends on

- [The cumulative-emissions climate–economy model and its first-order conditions](cumulative-emissions-model-and-hamiltonian-first-order-conditions.md)
- [Peak warming at the stationary point when warming is linear in cumulative emissions](peak-warming-at-the-stationary-point-with-linear-warming.md)

## Proof depends on

None.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Corollary 1 (equation (29)), printed p. 117; Appendix C (equations (35)–(37) and the peak-warming formula), printed pp. 125–126.
