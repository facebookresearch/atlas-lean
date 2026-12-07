# Forward guidance at the zero lower bound

In the [New Keynesian economy without common knowledge](new-keynesian-economy-without-common-knowledge.md), log-linearized as in [the New Keynesian model as a pair of beauty contests](the-new-keynesian-model-as-a-pair-of-beauty-contests.md), let $\theta < 1$, write $R_t$ for the
log-deviation of the gross nominal rate from its steady-state value, $y_t = c_t$ for output, and $\kappa = (\epsilon + 1/\sigma)\varkappa > 0$.

**Lemma 3.** If the firms have complete information, equilibrium output satisfies, at every $t$,

$$y_t = -\sigma R_t - \sigma\sum_{k\ge1}\beta^k\bar E^c_t[R_{t+k}] + \sum_{k\ge1}(1 - \beta + k\sigma\kappa)\beta^{k-1}\bar E^c_t[y_{t+k}] .$$

**Assumption 2 (monetary policy).** There is a known $T \ge 2$ such that the nominal rate is pegged at its zero-lower-bound value at every $t < T$; at every $t > T$
monetary policy replicates flexible-price outcomes; and $R_T = z + \eta$, with $z \sim N(0, \sigma_z^2)$ and $\eta \sim N(0, \sigma_\eta^2)$ independent of each other and of every other shock, $z$ realized at
$t = 0$ and $\eta$ at $t = T$, unpredictable before then.

**Assumption 3 (information).** At $t = 0$ each consumer and each firm observes $\omega_i = z + v_i$, with $v_i$ normal, mean $0$, and variance $\sigma_c^2 \ge 0$ for consumers and $\sigma_f^2 \ge 0$ for firms; no
other exogenous information arrives until $t = T$, when $R_T$ becomes common knowledge; and the markup and idiosyncratic shocks are arbitrarily volatile relative to $z$. Put

$$\lambda_c = \frac{\sigma_c^{-2}}{\sigma_c^{-2} + \sigma_z^{-2}},\qquad \lambda_f = \frac{\sigma_f^{-2}}{\sigma_f^{-2} + \sigma_z^{-2}},$$

both in $(0, 1]$, and let $y^{\mathrm{trap}}_0$ be period-$0$ output when $R_T$ is fixed at its steady-state value.

**Proposition 6 (forward guidance with common knowledge).** If $\lambda_c = \lambda_f = 1$, there is $\phi^*_T > \sigma$ with $y_0 = y^{\mathrm{trap}}_0 - \phi^*_T\,E_0[R_T]$ for all realizations, and $\phi^*_T$ is strictly
increasing in $T$ with $\phi^*_T \to \infty$ as $T \to \infty$.

**Proposition 7 (forward guidance without common knowledge).** If $\lambda_c < 1$ or $\lambda_f < 1$, there is $\phi_T$ with $y_0 = y^{\mathrm{trap}}_0 - \phi_T\,\bar E^c_0[R_T]$ for all realizations, and

1. $\sigma\beta^T < \phi_T < \phi^*_T$;
2. $\phi_T$ is strictly increasing in $\lambda_c$ and in $\lambda_f$, and $\phi_T/\phi^*_T$ is strictly decreasing in $T$ and tends to $0$ as $T \to \infty$.
3. Given the other parameters, there is $\bar\lambda > 0$ such that $\phi_T \to 0$ as $T \to \infty$ whenever $\lambda_c < \bar\lambda$.

*Planned proof.* The source proves Lemma 3 by substituting the New Keynesian Phillips curve, valid under complete information among firms, into its
spending condition (5) with $y_t = c_t$. It obtains Propositions 6–7 from the exponential structure of the belief hierarchy under Assumption 3, in which the
order-$h$ average expectations are $\lambda_c^{h-1}$ and $\lambda_f^{h-1}$ times the first-order ones, together with extensions of its dynamic results to this setting that it gives in an
online appendix, which is not held. The proof remains to be written.

Part 3 reads the source's "when $\lambda_c$ is sufficiently low" as the existence of such a threshold. Its numerical illustration and its interpretation of the friction
are not stated here.

## Depends on

- [New Keynesian economy without common knowledge](new-keynesian-economy-without-common-knowledge.md)
- [The New Keynesian model as a pair of beauty contests](the-new-keynesian-model-as-a-pair-of-beauty-contests.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section V, Lemma 3 with (22), Assumptions 2–3 with (23) and footnotes 25–27, and Propositions 6–7 with (24)–(25) (pp.2502–2506).
