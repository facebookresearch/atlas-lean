# Loci of the conditional dynamics in the evolutionary growth model

This page states the source's lemmas on the conditional dynamics of the [evolution of technology, population and the quality type](evolution-of-technology-population-and-the-quality-type.md).
It states them under the source's named assumptions. Only part 1 is proved here; the proofs of parts 2–6 are not stated here.

**Objects.** Effective resources per efficiency unit of labour are $x_t = A_tX/H_t$. Potential income is $z^i_t = x_t^\alpha h^i(g_t)$, where $h^i(g) = h(\epsilon(g; \beta^i), g)$, and $\tilde z = \tilde c/(1 - \gamma)$.

- *Labour supply.* Each adult of type $i$ works the fraction $f^i_t = 1 - \gamma$ if $z^i_t \ge \tilde z$ and $\tilde c/z^i_t$ otherwise.
- *Efficiency units.* They grow at the rate

    $$\mu_{t+1} = \frac{q_tn^a_tf^a_{t+1}h^a_{t+1} + (1 - q_t)n^b_tf^b_{t+1}h^b_{t+1}}{q_tf^a_th^a_t + (1 - q_t)f^b_th^b_t} - 1 .$$

- *Conditional dynamics.* For fixed $q$, $g_{t+1} = g(g_t; q) = \psi(e(g_t; q))$ and $x_{t+1} = x_t(1 + g_{t+1})/(1 + \mu_{t+1})$.
- *Loci.* $CC = \{(g, x) : z^b = \tilde z\}$ and $XX = \{(g, x) : x_{t+1} = x_t\}$. Write $g^b$ for the threshold below which type $b$ does not educate, and $\hat q$ for the critical
    fraction of the page above.

**Named assumptions of the source.**

- (A1) $h_e(0, 0) > 1/\tau$.
- (A2) $\epsilon_{gg}(g; \beta^i) < 0$ for $g > \underline g(\beta^i)$ and $\beta^i > \underline\beta$.
- (A3) $dh^i(g)/dg < 0$ for $g > 0$.
- (A4) $\grave x(0, 0) < \breve x(0; 0)$. Here $\grave x$ is the level of $x$ at which type-$b$ fertility is at replacement and $\breve x$ the level at which the two types' fertility rates are equal, as in [fertility of quality and quantity types](fertility-of-quality-and-quantity-types.md).
- (A5) $\epsilon(g; \beta^b) > \psi^{-1}(g)$ for some $g > 0$: when $q = 0$, average education exceeds the level that sustains progress at rate $g$.
- (A6) $\mu_g \le 0$, $\lim_{g\to\infty}\mu(g, x^{CC}(g); q) \le 0$, and $\mu(0, x^{CC}(0); q) > g(0; q)$.
- (A7) $\hat g(0) < \bar g^H(0)$.
- (A8) $x^{XX}(g; q) < \breve x(g; q)$ for $g \in [0, g^b]$ and $q \in [0, \hat q]$.

**Statements.**

1. *The CC locus* (Lemma 8). Under (A1) and (A3), $CC$ is the graph of

    $$x^{CC}(g) = \bigl(\tilde z/h^b(g)\bigr)^{1/\alpha},$$

    which is strictly increasing on $[0, \infty)$, with $x^{CC}(0) = (\tilde c/(1-\gamma))^{1/\alpha}$.

2. *Growth of efficiency units* (Lemma 5). Under (A1) and (A3):
    - for $z^b_t > \tilde c$, $\mu_{t+1} = \mu(g_t, x_t, q_t)$;
    - for $z^b_t \ge \tilde z$, $\mu_g < 0$;
    - $\mu_x > 0$ if $x_t < x^{CC}(g_t)$, and $\mu_x = 0$ if $x_t \ge x^{CC}(g_t)$;
    - at $g_{t+1} = g_t$, $\mu_q$ has the sign of $n^a_t - n^b_t$.

3. *Steady states of technology and education* (Lemma 6). Under (A1), (A2) and (A5), for $q = 0$, the conditional system has two locally stable steady states:
    $(0, 0)$, and $(\bar g^H, \bar e^H)$ with $\bar g^H > g^b$.

4. *The XX locus* (Lemma 9). Under (A3)–(A6), for each $q$ there is $\hat g(q) > 0$, decreasing in $q$, such that:
    - $XX$ is vertical at $g = \hat g(q)$ for $x \ge x^{CC}(\hat g(q))$;
    - on $[0, \hat g(q))$, $XX$ is the graph of a strictly increasing function $x^{XX}(g; q) > 0$ lying strictly below $x^{CC}$;
    - $XX$ is empty for $g > \hat g(q)$.

5. *Intersection* (Corollary 1). For each $q$, $XX \cap CC$ is the single point $(\hat g(q), x^{CC}(\hat g(q)))$.
6. *Position of the threshold* (Lemma 10). Under (A2)–(A6) and (A8), $\hat g(q) > g^b$ for every $q \in [0, \hat q]$.

*Proof of part 1.* $z^b = x^\alpha h^b(g)$ equals $\tilde z$ exactly when $x = (\tilde z/h^b(g))^{1/\alpha}$. By (A3), $h^b$ is strictly decreasing on $(0, \infty)$, and by continuity on $[0, \infty)$; so
$x^{CC}$ is strictly increasing. At $g = 0$, $\epsilon(0; \beta^b) = 0$ and $h(0, 0) = 1$, so $h^b(0) = 1$. $\square$

*Parts 2–6: proofs not stated here.* The source proves them by appeal to the properties of the functions above, under the stated assumptions, and with phase diagrams.
The statements are recorded here precisely. Their proofs are held for an independent derivation, and these parts are not yet ready.

## Depends on

- [Evolution of technology, population and the quality type](evolution-of-technology-population-and-the-quality-type.md)
- [Technological progress and the quantity–quality choice](technological-progress-and-the-quantity-quality-choice.md)
- [Fertility of quality and quantity types](fertility-of-quality-and-quantity-types.md)

## Proof depends on

None.

## Sources

- O. Galor and O. Moav, "Natural selection and the origin of economic growth", *Quarterly Journal of Economics* 117(4):1133–1191, 2002, <https://doi.org/10.1162/003355302320935007>, Sections II–III (Assumptions A1–A4, equations (14)–(15) and (24)–(25), Lemma 5) and Appendices 1–2 (Assumptions A5–A8, Lemmas 6 and 8–10, Corollary 1) (printed pp.1151–1161, 1183–1189).
