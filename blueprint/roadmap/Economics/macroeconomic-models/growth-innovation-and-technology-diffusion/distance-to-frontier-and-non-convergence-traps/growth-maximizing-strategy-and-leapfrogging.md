# Growth-maximizing strategy and leapfrogging

In the setting of [equilibrium dynamics and the non-convergence trap](equilibrium-dynamics-and-non-convergence-trap.md), assume its standing hypotheses,
including $(1-\sigma)\eta/\sigma < \lambda\gamma$ and $\lambda < 1$. Write $a_t = \Psi_1(a_{t-1})$ for the investment-based branch ($R = 1$) of the law of motion and $a_t = \Psi_0(a_{t-1})$ for the
innovation-based branch ($R = 0$).

1. *Growth-maximizing switch point.* Let

    $$\hat a = \frac{\eta(1-\sigma)}{\lambda\gamma\sigma} \in (0, 1).$$

    Then $\Psi_1(a) > \Psi_0(a)$ for $a < \hat a$ and $\Psi_1(a) < \Psi_0(a)$ for $a > \hat a$. So for each $a_{t-1}$ the larger $a_t$ comes from $R = 1$ below $\hat a$ and from $R = 0$ above it.

2. *Competition level at which the equilibrium switch is growth-maximizing.* $a_r(\mu, \delta) = \hat a$ if and only if

    $$\delta = \tilde\delta(\mu) = \frac{\kappa(1-\phi)}{N\frac{1+r}{1+g}\mu\sigma\eta} .$$

    Since $a_r$ is increasing in $\delta$, $a_r(\mu, \delta) > \hat a$ for $\delta > \tilde\delta(\mu)$ and $a_r(\mu, \delta) < \hat a$ for $\delta < \tilde\delta(\mu)$.

3. *Leapfrogging.* Let two economies start from the same $a_0$ with competition parameters $\delta_1, \delta_2 \in (\delta_L, \delta_H)$ such that
    $a_r(\mu, \delta_1) < a_0 < \hat a < a_r(\mu, \delta_2)$, and write $a^{(1)}_t$, $a^{(2)}_t$ for their paths.

    - $a^{(2)}_1 > a^{(1)}_1$: economy 2 grows faster at first.
    - If moreover $a_{\mathrm{trap}} < a_r(\mu, \delta_2)$, then $a^{(1)}_t \to 1$ and $a^{(2)}_t \to a_{\mathrm{trap}} < 1$. So $a^{(1)}_t > a^{(2)}_t$ for all large $t$.

*Proof.*

*Part 1.* From the two branches,

$$2(1+g)\bigl[\Psi_1(a) - \Psi_0(a)\bigr] = (1-\lambda)\bigl[(1-\sigma)\eta - \sigma\lambda\gamma a\bigr].$$

With $\lambda < 1$ this has the sign of $\hat a - a$, and $\hat a < 1$ by hypothesis.

*Part 2.* By the formula for $a_r$,

$$a_r(\mu, \delta) = \hat a \iff \Bigl[(1-\mu)(1-\sigma) + \frac{1+r}{1+g}\mu\sigma\Bigr]\eta - \frac{\kappa(1-\phi)}{\delta N} = (1-\mu)(1-\sigma)\eta,$$

which is $\delta = \tilde\delta(\mu)$. Monotonicity in $\delta$ is stated on the linked page.

*Part 3.*

- *Strategies at $a_0$.* By the linked page, economy 1 uses $R = 0$ at $a_0 > a_r(\mu, \delta_1)$ and economy 2 uses $R = 1$ at $a_0 < a_r(\mu, \delta_2)$.
- *First period.* $a^{(2)}_1 = \Psi_1(a_0) > \Psi_0(a_0) = a^{(1)}_1$ by part 1, as $a_0 < \hat a$.
- *Limits.* Parts 3 and 2 of the linked page give the limits of the two economies. $\square$

The source states these in its Section 4.4, equations (28)–(29), together with the threshold $\delta^*(\mu)$ defined by $a_r[\mu, \delta^*(\mu)] = a_{\mathrm{trap}}$. Its welfare analysis
(Appendix C) and its footnote bounds on $\tilde\delta(\mu)$ relative to $\delta_L$ and $\delta_H$ are not stated here. The proofs are this page's own.

## Depends on

- [Equilibrium dynamics and the non-convergence trap](equilibrium-dynamics-and-non-convergence-trap.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, P. Aghion and F. Zilibotti, "Distance to frontier, selection, and economic growth", *Journal of the European Economic Association* 4(1):37–74, 2006, <https://doi.org/10.1162/jeea.2006.4.1.37>, Section 4.4, equations (28)–(29) and footnote 13.
