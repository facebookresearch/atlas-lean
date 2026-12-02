# Richer countries demand relatively more high quality at equal variety

In the [many-country, many-quality quality trade model](many-country-quality-trade-model.md), under Assumption 2, fix any vector $\tilde n = (\tilde n_\omega)_{\omega \in Q}$ with positive entries and write $G^k_q = G^k_q(\tilde n)$ as in (22).

**Theorem (Lemma 1 of the source).** For countries $k' > k$ and qualities $q' > q$,

$$\frac{G^{k'}_{q'}(\tilde n)}{G^{k'}_q(\tilde n)} > \frac{G^k_{q'}(\tilde n)}{G^k_q(\tilde n)},$$

that is, $G^k_q(\tilde n)$ is strictly log-supermodular in $(q, k)$. The same holds with $G^k_q$ multiplied by any populations $N^k > 0$.

**Proof.** Put $D(y) = \sum_\omega\tilde n_\omega^{\theta_\omega}\phi_\omega(y) > 0$; it does not depend on the country. For each country $j$ define the density on $[y_{\min}, \infty)$

$$w^j(y) = \frac{\phi_q(y)g^j(y)/D(y)}{\int_{y_{\min}}^\infty\phi_q(z)g^j(z)/D(z)\,dz};$$

the integral is finite and positive, since $0 < \phi_q/D \le \tilde n_q^{-\theta_q}$ and $g^j > 0$ there. Let

$$\psi(y) = \phi_{q'}(y)/\phi_q(y) = e^{(q' - q)y + c_qq - c_{q'}q' + \theta_q - \theta_{q'}},$$

which is continuous and strictly increasing because $q' > q$. Then $\psi w^j$ is integrable, since $\phi_{q'}/D \le \tilde n_{q'}^{-\theta_{q'}}$, and by (22)

$$\frac{G^j_{q'}(\tilde n)}{G^j_q(\tilde n)} = \frac{\tilde n_{q'}^{\theta_{q'} - 1}}{\tilde n_q^{\theta_q - 1}}\int_{y_{\min}}^\infty\psi(y)w^j(y)\,dy.$$

So it suffices to show $\int\psi w^{k'} > \int\psi w^k$.

The ratio $R(y) = w^{k'}(y)/w^k(y)$ is a positive constant times $g^{k'}(y)/g^k(y)$, so by Assumption 2 it is strictly increasing on $[y_{\min}, \infty)$. Since $\int w^{k'} = \int w^k = 1$, $R$ cannot be $< 1$ everywhere, nor $\ge 1$ everywhere: in that case $R > 1$ except possibly at $y_{\min}$, and $\int w^{k'} > \int w^k$. So $y_0 = \inf\{y \ge y_{\min} : R(y) \ge 1\}$ is a finite number, $R < 1$ on $[y_{\min}, y_0)$ and $R > 1$ on $(y_0, \infty)$. Hence $w^{k'} - w^k < 0$ on $[y_{\min}, y_0)$ and $> 0$ on $(y_0, \infty)$, while $\psi - \psi(y_0)$ has the same signs there. Therefore

$$\int\psi w^{k'} - \int\psi w^k = \int_{y_{\min}}^\infty\bigl(w^{k'}(y) - w^k(y)\bigr)\bigl(\psi(y) - \psi(y_0)\bigr)\,dy > 0,$$

because the integrand is positive except at $y_0$ (and the term $\psi(y_0)\int(w^{k'} - w^k)$ vanishes). Multiplying $G^j_q$ by $N^j$ does not change the ratio over $q$.

## Depends on

- [Many-country, many-quality version of the quality trade model](many-country-quality-trade-model.md)

## Proof depends on

No page: the proof compares two integrals through a single sign change, as shown above.

## Sources

- P. Fajgelbaum, G. M. Grossman and E. Helpman, "Income distribution, product quality, and international trade", *Journal of Political Economy* 119(4):721–765, 2011, <https://doi.org/10.1086/662628>: Section VII, Lemma 1 on p. 751 ("Under assumption 2, the function $G^k_q(\tilde n)$ is log supermodular in $(q, k)$, so that $G^{k'}_{q'}(\tilde n)/G^{k'}_q(\tilde n)$ ${}> G^k_{q'}(\tilde n)/G^k_q(\tilde n)$ for all $k' > k$ and $q' > q$"), fn. 32–33, and its proof in Appendix E.1, p. 761. The source proves it from Athey (2002), Lemma 2 (Ahlswede–Daykin), that integration preserves log-supermodularity. The page instead uses an elementary single-crossing argument, of the kind in Appendix E.2 (p. 762), which needs no external prerequisite. The page reads Assumption 2 with densities positive on $[y_{\min}, \infty)$, as in [the model page](many-country-quality-trade-model.md). Read in the published version (extracted text).
