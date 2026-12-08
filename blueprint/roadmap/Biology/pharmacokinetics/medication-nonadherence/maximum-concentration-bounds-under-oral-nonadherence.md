# Maximum concentration bounds under oral nonadherence

In the one-compartment oral nonadherence model, the supremum drug concentration over all deterministic adherence patterns equals the perfect-adherence peak for the single-dose protocol, and is bounded above by the perfect-adherence peak plus one single-dose peak for the double-dose protocol.

**Setting.** Work in the [one-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md) with $k_a, k_e > 0$ ($k_a \neq k_e$), $\tau > 0$, $\alpha = e^{-k_e \tau}$, $\beta = e^{-k_a \tau}$, $C_0 = \frac{DF}{V k_e \tau}$, and periodic perfect-adherence profile $C^{\mathrm{perf}}(t)$ on $[0, \tau]$. Define the single-dose response $b(s) = \kappa(\alpha^{s/\tau} - \beta^{s/\tau})$ for $s \ge 0$ and the peak times

$$
t^* = \frac{\tau \ln\!\left(\dfrac{(1 - \alpha)\ln\beta}{(1 - \beta)\ln\alpha}\right)}{\ln(\alpha/\beta)} \in (0, \tau), \qquad s^* = \frac{\tau \ln(\ln\beta / \ln\alpha)}{\ln(\alpha/\beta)} = \frac{\ln(k_a / k_e)}{k_a - k_e} > 0.
$$

**Theorem.**

1. *Single-dose protocol.*

    $$
    \sup_{t \in [0, \tau],\,N \ge 0} c^{\mathrm{perf}}(N\tau + t) = \sup_{t \in [0, \tau],\,N \ge 0,\,\xi} c^{\mathrm{single}}(N\tau + t) = \sup_{t \in [0, \tau],\,\xi} C^{\mathrm{single}}(t) = \sup_{t \in [0, \tau]} C^{\mathrm{perf}}(t) = C^{\mathrm{perf}}(t^*),
    $$

    and the maximum relative overshoot satisfies

    $$
    \theta^{\mathrm{single}} = \theta^{\mathrm{perf}} = \frac{k_a k_e \tau}{k_a - k_e}\left(\frac{\left(\frac{k_e(e^{k_a \tau} - 1)}{k_a(e^{k_e \tau} - 1)}\right)^{\frac{k_e}{k_a - k_e}}}{e^{k_e \tau} - 1} - \frac{\left(\frac{k_e(e^{k_a \tau} - 1)}{k_a(e^{k_e \tau} - 1)}\right)^{\frac{k_a}{k_a - k_e}}}{e^{k_a \tau} - 1}\right) - 1 > 0.
    $$

2. *Double-dose protocol.*

    $$
    \sup_{t \in [0, \tau],\,N \ge 0,\,\xi} c^{\mathrm{double}}(N\tau + t) = \sup_{t \in [0, \tau],\,\xi} C^{\mathrm{double}}(t) \le C^{\mathrm{perf}}(t^*) + b(s^*),
    $$

    and since $b(s^*)/C_0 = \tau\,k_a^{k_e/(k_e - k_a)} k_e^{k_a/(k_a - k_e)}$, the maximum relative overshoot satisfies

    $$
    \theta^{\mathrm{double}} \le \theta^{\mathrm{perf}} + \tau\,k_a^{\frac{k_e}{k_e - k_a}} k_e^{\frac{k_a}{k_a - k_e}}.
    $$

## Depends on

- [One-compartment oral nonadherence model](one-compartment-oral-nonadherence-model.md)

## Proof depends on

- [Large-time drug concentration under random nonadherence](large-time-drug-concentration-under-random-nonadherence.md)

## Proof sketch

For any dosing protocol with $f \ge 0$, distributional convergence from [large-time drug concentration under random nonadherence](large-time-drug-concentration-under-random-nonadherence.md) under an i.i.d. Bernoulli($p$) measure (where every finite cylinder has positive probability, making $\sup_\xi$ equal to the essential supremum) equates $\sup_{t, N, \xi} c(N\tau + t)$ and $\sup_{t, \xi} C(t)$. Under the single-dose protocol, nonnegativity of the kernel $K_n(t) = \kappa(\alpha^{n + t/\tau} - \beta^{n + t/\tau}) \ge 0$ makes $\xi \equiv 1$ maximal, and differentiating $C^{\mathrm{perf}}(t)$ locates its unique maximum on $[0, \tau]$ at $t^*$. Under the double-dose protocol, $g_n = f^{\mathrm{double}}(X_{-n}) \in \{0, 1, 2\}$ satisfies $g_n = 2 \implies g_{n+1} = 0$. Unimodality of $n \mapsto K_n(t)$ (strictly increasing up to $n^*$ and nonincreasing thereafter) forces any maximizer to have $g_n = 1$ for $n < n^*$ and $g_n = 0 \implies g_{n-1} = 2$. Letting $n' = \inf\{n \ge 0 : g_n = 2\} \ge n^*$, partial sums $S_n = \sum_{i=n'+1}^{n-1} (1 - g_i)$ remain nonnegative for $n \ge n' + 1$, so summation by parts gives

$$
C^{\mathrm{double}}(t) \le C^{\mathrm{perf}}(t) + K_{n'}(t) \le C^{\mathrm{perf}}(t^*) + b(s^*).
$$

## Sources

- Elijah D. Counterman and Sean D. Lawley, "Designing Drug Regimens that Mitigate Nonadherence", *Bulletin of Mathematical Biology* 84(1) (2022), 20, <https://doi.org/10.1007/s11538-021-00976-3>; theorem and proof locators verified in the authors' manuscript arXiv:2108.08358 (2021), Section 3.4 (Theorem 5, Eqs. (40)–(45)) and Appendix (Proof of Theorem 5, Eqs. (74)–(94)), <https://doi.org/10.48550/arXiv.2108.08358>.
