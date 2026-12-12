# The permit bank under a bank-indexed allocation adjustment is Gaussian

Let $W$ be a real Brownian motion, and fix $T > 0$, $r > 0$, an adjustment rate $\delta \ge 0$, a target bank $c \ge 0$ and an initial bank $B_0$. Let $f$ and $g$ be bounded measurable functions on $[0, T]$: the pre-adjustment allocation rate and the expected emission rate. Let $\kappa$ be bounded measurable with $\kappa = 0$ on $[\tilde t, T]$ for some $\tilde t < T$, and put $\varepsilon_t = \int_0^t\kappa_s\, dW_s$ for the emission shocks. Put $h_t = re^{rt}/(e^{rT} - e^{rt})$ and $V_t = (\delta + r)/(e^{(\delta + r)(T - t)} - 1)$ for $t < T$.

Under the responsive mechanism, the allocation rate at time $t$ is $f_t + \delta(c - B_t)$. The aggregate bank then satisfies

$$
dB_t = \big(f_t + \delta(c - B_t) - g_t + \alpha_t\big)dt - d\varepsilon_t,
$$

so that

$$
B_t = B_0e^{-\delta t} + \int_0^t e^{\delta(s - t)}\big(\alpha_s + f_s + \delta c - g_s\big)\, ds - \int_0^t e^{\delta(s - t)}\, d\varepsilon_s.
$$

Here aggregate abatement $\alpha$ is the equilibrium abatement of [equilibrium abatement, trading and the permit price](equilibrium-abatement-trading-and-the-permit-price.md): $\alpha_0 = rR_0/(e^{rT} - 1)$ and $d\alpha_t = r\alpha_t\, dt + h_t\, dM_t$, where $M_t = \mathbb E_t[Y(0, T)]$ is the martingale of revisions of expected required abatement. Banks must meet the compliance condition $\mathbb E_t[B_T] = c$ for every $t$.

**Theorem.**

1. $dM_t = (V_t/h_t)\, d\varepsilon_t$, so

    $$
    \alpha_t = e^{rt}\big(\alpha_0 + \int_0^t e^{-rs}V_s\, d\varepsilon_s\big).
    $$

2. For $t < T$,

    $$
    B_t = a_t - \frac{e^{rt}}{V_t}\int_0^t e^{-rs}V_s\, d\varepsilon_s, \qquad a_t = B_0e^{-\delta t} + \frac{r(e^{rt} - e^{-\delta t})}{(\delta + r)(e^{rT} - 1)}R_0 + \int_0^t e^{\delta(s - t)}\big(f_s - g_s + \delta c\big)\, ds,
    $$

    and the condition $B_T = c$ gives

    $$
    R_0 = -\frac{(\delta + r)(e^{rT} - 1)}{r(e^{rT} - e^{-\delta T})}\Big(B_0e^{-\delta T} + \int_0^T e^{\delta(s - T)}\big(f_s - g_s + \delta c\big)\, ds - c\Big).
    $$

3. $B_t$ is normal with mean $a_t$ and variance

    $$
    b_t^2 = \dfrac{e^{2rt}}{V_t^2}\displaystyle\int_0^t e^{-2rs}V_s^2\kappa_s^2\, ds.
    $$

    Hence, if $b_t > 0$, the probability that $B_t$ lies in a band $[l_t, u_t]$ is $\Phi\big((u_t - a_t)/b_t\big) - \Phi\big((l_t - a_t)/b_t\big)$, where $\Phi$ is the standard normal distribution function.

A proof is not yet written on this page. The outline below lists its steps and the results it uses.

*Sketch.* From the bank formula at $T$ and $\mathbb E_t[B_T] = c$, the process

$$
\mathbb E_t\big[\int_0^T e^{\delta s}\alpha_s\, ds\big] - \int_0^t e^{\delta s}\, d\varepsilon_s
$$

is constant. Since $\mathbb E_t[\alpha_s] = e^{r(s - t)}\alpha_t$ for $s \ge t$, the first term is $\int_0^t e^{\delta s}\alpha_s\, ds + \alpha_te^{-rt}K(t)$, where $K(t) = \big(e^{(\delta + r)T} - e^{(\delta + r)t}\big)/(\delta + r)$. Its differential is $K(t)e^{-rt}h_t\, dM_t$. Equating this with $e^{\delta t}\, d\varepsilon_t$ gives part 1, because $e^{(\delta + r)t}/K(t) = V_t$. Substituting $\alpha$ into the bank formula, and exchanging the order of integration with

$$
V_u/(\delta + r) = e^{(\delta + r)u}/\big(e^{(\delta + r)T} - e^{(\delta + r)u}\big),
$$

turns the coefficient of $d\varepsilon_u$ into $-e^{r(t - u)}V_u/V_t$. This gives part 2, and $V_t \to \infty$ as $t \uparrow T$ removes the stochastic term at $T$. Part 3 is the law of a Wiener integral with a deterministic integrand.

These are the source's equations (11)–(16), the normal law of the bank, and the band probability $\lambda = C(\delta)$ in its Appendix A.

## Depends on

- [Equilibrium abatement, trading and the permit price](equilibrium-abatement-trading-and-the-permit-price.md)

## Proof outline

Steps:

- *Normal law.* The random part of $B_t$ is $\int_0^t\phi_t\, dW$ with the deterministic, bounded integrand $\phi_t(s) = -(e^{rt}/V_t)e^{-rs}V_s\kappa_s$, so part 3 follows from [Wiener integrals of deterministic integrands are Gaussian](../../../Probability/stochastic-calculus/it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md).
- *Proof step.* Conditional expectations of the stochastic integral: $\mathbb E_t\big[\int_t^s\psi\, dM\big] = 0$ for the martingale $M$, which gives $\mathbb E_t[\alpha_s] = e^{r(s - t)}\alpha_t$ by the [martingale property for progressive integrands](../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md).
- *Product rule.* For a deterministic $C^1$ function $\Psi$ on $[0, T]$ and $X_t = \int_0^t\phi\, dW$ with $\phi$ deterministic and bounded, [Itô's formula for Itô processes](../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md) with $f(t, x) = \Psi(t)x$ gives $\Psi(t)X_t = \int_0^t\Psi'(s)X_s\, ds + \int_0^t\Psi(s)\phi(s)\, dW_s$. This gives the exchange of integration order and the differential of $\alpha_te^{-rt}K(t)$.
- *Proof step.* The identification of the martingale $M$ from the compliance condition: a continuous martingale with $M_0$ given is determined by its increments against $d\varepsilon$.

## Proof depends on

- [Wiener integrals of deterministic integrands are Gaussian](../../../Probability/stochastic-calculus/it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md)
- [Itô's formula for Itô processes with locally integrable coefficients](../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md)
- [Martingale property for progressive integrands](../../../Probability/stochastic-calculus/it-integral/martingale-ito-integral-of-is-progressiv.md)

## Sources

- S. Kollenberg and L. Taschini, "Emissions trading systems with cap adjustments", *Journal of Environmental Economics and Management* 80:20–36, 2016, <https://doi.org/10.1016/j.jeem.2016.09.003>; accepted manuscript (LSE Research Online): Section 2.3 (the responsive mechanism and the bank confidence interval), PDF pp. 10–12; Appendix A, "The Bank under the Responsive Mechanism", equations (11)–(16), the normal law and the band probability, PDF pp. 22–24.
