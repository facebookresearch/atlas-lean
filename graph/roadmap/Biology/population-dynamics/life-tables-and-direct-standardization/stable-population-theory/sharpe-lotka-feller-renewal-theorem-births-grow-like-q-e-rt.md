# Sharpe–Lotka–Feller renewal theorem for births

In Lotka's renewal model the births $B(t)$ at time $t$ are the births $G(t)$ to women alive at time $0$ plus the births to women born since, $B(t) = G(t) + \int_0^t B(t - a)\, \varphi(a)\, da$, where $\varphi(a) = l(a) m(a)$ is the net maternity function, $l$ the survivorship and $m$ the age-specific fertility (the model of Sharpe and Lotka 1911, treated rigorously by Feller 1941, Section 2). Let $\varphi \ge 0$ be measurable with total fertility $1 < \int_0^\infty \varphi < \infty$. Then the characteristic equation $\int_0^\infty e^{-ra}\varphi(a)\, da = 1$ has a real root $r > 0$ (Feller 1941, Theorem 3 (iii); Hyrien and Yanev 2012, Section 4); it is unique, because the left side is strictly decreasing in $r$ where it is finite. Put $f(a) = e^{-ra}\varphi(a)$, a probability density, and $G_r(t) = e^{-rt}G(t)$, and assume the hypotheses of Feller (1941, Theorem 4 and the Remark after it, p. 253), applied to these exponentially tilted functions: for some integer $n \ge 2$ the moments $m_k = \int_0^\infty a^k f(a)\, da$ are finite for $k \le n$, the functions $a^k f(a)$ are of bounded total variation over $(0, \infty)$ for $k \le n - 2$, and $G \ge 0$ is measurable and bounded on finite intervals with $\int_0^\infty G_r(s)\, ds < \infty$, $t^{n-2} G_r(t) \to 0$ and $t^{n-2}\int_t^\infty G_r(s)\, ds \to 0$ as $t \to \infty$. Write $\mu_r = m_1 = \int_0^\infty a\, e^{-ra}\varphi(a)\, da$, and let $B$ be the solution of the renewal equation that is bounded on compact sets. Then

$$e^{-rt} B(t) \to Q = \frac{1}{\mu_r}\int_0^\infty e^{-rt} G(t)\, dt \qquad (t \to \infty),$$

so births ultimately grow like $Q e^{rt}$. A nonzero exponential $c\,e^{rt}$ does not solve the homogeneous half-line equation ($G = 0$): at $t = 0$ that equation forces $B(0) = 0$. The exponentials solve instead the full-history equation $B(t) = \int_0^\infty B(t - a)\,\varphi(a)\,da$ for every real $t$, and these solutions are characterized by the [renewal equation for exponential growth](../../../epidemiology/reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/renewal-exp-iff.md). On the half-line, $c\,e^{rt}$ solves the renewal equation above with the inherited forcing $G(t) = c\,e^{rt}\int_t^\infty e^{-ra}\varphi(a)\,da$, the births to women born before time $0$ in a population that has always grown at rate $r$; this $G$ satisfies the hypotheses of the theorem and gives $Q = c$. The theorem shows that every solution of the half-line equation with $G$ as above is asymptotic to $Q e^{rt}$.

The derivation is explicit. Put $B_r(t) = e^{-rt}B(t)$. Multiplying the renewal equation by $e^{-rt}$ gives $B_r = G_r + B_r * f$ (Feller 1941, Section 4, Lemma), a renewal equation whose kernel $f$ is a probability density with mean $\mu_r$. Applied to this equation, Feller's Theorem 4 gives, as in the Remark after it (p. 253), $B(t) \sim (b'/m_1')\, e^{\sigma' t}$ with $\sigma' = r$, $b' = \int_0^\infty e^{-rt} G(t)\, dt$ and $m_1' = \mu_r$, which is the limit above. The same limit for a monotone $G_r$, through the key renewal theorem for directly Riemann integrable functions, is a separate target (Expansion item 3).

## Depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md)
- [Renewal equation for exponential growth](../../../epidemiology/reproduction-numbers/euler-lotka-equation-and-the-reproduction-number/renewal-exp-iff.md)

## Expansion

1. State the half-line birth model with $G$ accounting for births to women alive at time zero. Establish existence and uniqueness of its nonnegative solution bounded on compact intervals when $\varphi$ and $G$ are bounded on finite intervals and have convergent Laplace integrals (Feller 1941, Section 2 and Theorem 2).
2. The [exponential reduction](exponential-tilt-of-renewal-equation.md) gives the probability density $f$. Starting from the [cumulative renewal function](cumulative-renewal-function.md) for the law with density $f$, identify the positive-order renewal measure with the density $u=\sum_{n\ge 1} f^{*n}$ and establish the solution formula $B_r(t)=G_r(t)+\int_0^t G_r(t-x)u(x)\,dx$.
3. As a separate result, derive the same limit $e^{-rt}B(t)\to Q$ when a real characteristic root $r$ exists (for example, when $1\le\int_0^\infty\varphi<\infty$), $\mu_r<\infty$, and $G_r$ is non-increasing and integrable. This uses the reduction and representation in item 2, the finite-mean key renewal theorem for directly Riemann integrable forcing (Hyrien and Yanev 2012, Section 4, Theorem A(i)), and a separate proof that such a $G_r$ is directly Riemann integrable.
4. Establish the limit $Q=\mu_r^{-1}\int_0^\infty e^{-rt}G(t)\,dt$ under the moment, variation, and forcing hypotheses of Feller's Theorem 4 and the following Remark. State and prove the zero limit $e^{-rt}B(t)\to 0$ separately for a regime allowing $\mu_r=\infty$, with explicit hypotheses on the forcing.

## Proof depends on

- [Exponential tilting of a half-line renewal equation](exponential-tilt-of-renewal-equation.md)
- [Cumulative renewal function](cumulative-renewal-function.md)

## Sources

- Original result: W. Feller, On the integral equation of renewal theory, Ann. Math. Statist. 12 (1941), 243–267, Section 2 (the population model), Theorem 2 (p. 249, the unique non-negative solution bounded on finite intervals), Section 4, Lemma (p. 250, the exponential reduction), Theorem 3 (iii) (p. 251, the positive root) and Theorem 4 with the Remark after it (p. 253, the asymptotic). Open access at Project Euclid. <https://doi.org/10.1214/aoms/1177731708>
- O. Hyrien and N. M. Yanev, Asymptotic behavior of cell populations described by two-type reducible age-dependent branching processes with non-homogeneous immigration, Math. Popul. Stud. 19(4) (2012), 164–176, Section 4: Theorem A(i) (the key renewal theorem for directly Riemann integrable functions), the existence of the Malthusian parameter when the total mass is at least $1$, and the exponential reduction, eq. (10). Open copy at PMC: <https://pmc.ncbi.nlm.nih.gov/articles/PMC3468160/>. <https://doi.org/10.1080/08898480.2012.718934>
- Original result: F. R. Sharpe and A. J. Lotka, A problem in age-distribution, Philos. Mag. 21 (1911), 435–438. <https://doi.org/10.1080/14786440408637050>
