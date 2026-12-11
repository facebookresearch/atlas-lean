# Exists unique single Switch optimal

Let $\gamma > 0$ (recovery rate), $\sigma_0 > 0$ (basic reproduction number) and $T > 0$, and
start the normalized SIR model from susceptible and infected fractions $x_0 > 0$, $y_0 > 0$ with
$x_0 + y_0 \le 1$; $x_u$ is the susceptible fraction of the uncontrolled solution (reproduction
number $\sigma_0$) from that state. There is a $\tau \in [0, T)$ such that the single-switch control
$\sigma^*$ ($\sigma_0$ for $t < \tau$, $0$ for $\tau \le t \le T$, $\sigma_0$ for $t > T$) is
admissible and has a controlled solution, and for every admissible control $\sigma$ (measurable,
$0 \le \sigma(t) \le \sigma_0$ on $[0, T]$, $\sigma(t) = \sigma_0$ for $t > T$) with a controlled
solution (integral form, no running cost), the final susceptible fraction of the uncontrolled
continuation from the state at time $T$ is at most that of $\sigma^*$, with equality if and only if
$\sigma = \sigma^*$ almost everywhere on $[0, T]$. If $x_0 \le 1 / (\sigma_0 (1 - e^{-\gamma T}))$,
then $\tau = 0$; otherwise $\tau \in (0, T)$ is the unique $s \in (0, T)$ with
$x_u(s) = 1 / (\sigma_0 (1 - e^{-\gamma (T - s)}))$.

## Sources

- D. I. Ketcheson, "Optimal control of an SIR epidemic through finite-time non-pharmaceutical intervention", Journal of Mathematical Biology 83 (2021), 7, Sections 2–3, Theorems 1–3, https://doi.org/10.1007/s00285-021-01628-9.
