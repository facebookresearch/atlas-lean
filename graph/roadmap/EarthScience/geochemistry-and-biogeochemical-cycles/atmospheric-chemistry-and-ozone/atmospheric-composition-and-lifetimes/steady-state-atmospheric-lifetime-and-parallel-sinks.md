# Steady-state atmospheric lifetime and harmonic sum of parallel sinks

In a one-box budget $dm/dt = E - \sum_{i=1}^N m/\tau_i$ with constant source $E \ge 0$ and positive sink times $\tau_i$, the burden relaxes with e-folding time $\tau = (\sum_i \tau_i^{-1})^{-1}$ to the unique steady state $E\tau$, sink $i$ carries the fraction $\tau/\tau_i$ of the total loss coefficient, and $\tau < \min_i \tau_i$ when $N \ge 2$.

Let $m(t) \ge 0$ be the mass (or number of moles) of a trace species in a well-mixed atmospheric box, $E \ge 0$ a constant source rate, and let $N \ge 1$ independent first-order sinks (oxidation, photolysis, deposition, uptake) act with constant rate coefficients $k_i = 1/\tau_i > 0$, $i = 1, \dots, N$:

$$
\frac{dm}{dt} = E - \sum_{i=1}^{N} \frac{m}{\tau_i}, \qquad m(0) = m_0 \ge 0.
$$

**Theorem.** Set $k = \sum_{i=1}^N k_i > 0$ and $\tau = 1/k$.

1. The unique differentiable solution on $t \ge 0$ is $m(t) = E\tau + (m_0 - E\tau)\,e^{-t/\tau}$. It stays nonnegative and converges monotonically to $m_{\mathrm{ss}} = E\tau$, the only equilibrium.
2. At steady state with $E > 0$, the lifetime equals burden over total loss, $\tau = m_{\mathrm{ss}}/E$, and sink $i$ removes the fraction $f_i = \tau/\tau_i$ of the source, with $\sum_{i=1}^N f_i = 1$.
3. $\tau \le \min_i \tau_i$, with equality exactly when $N = 1$; for $N \ge 2$ the inequality is strict.

*Proof.* The equation reads $m' = E - km$. The explicit relaxation solution of the one-box energy balance, with heat capacity $1$, feedback parameter $k$ and forcing $E$, shows that the displayed function solves it with $m(0) = m_0$. For uniqueness, the difference $d$ of two solutions satisfies $d' = -kd$ and $d(0) = 0$, so $(d\,e^{kt})' = 0$ and $d \equiv 0$. Writing $m(t) = E\tau(1 - e^{-t/\tau}) + m_0 e^{-t/\tau}$ shows $m(t) \ge 0$. At equilibrium $E = k\,m_{\mathrm{ss}}$, and the loss through sink $i$ is $k_i m_{\mathrm{ss}} = (k_i/k)E$. For any index $j$, $1/\tau = 1/\tau_j + \sum_{i \ne j} 1/\tau_i \ge 1/\tau_j$, and the inequality is strict as soon as one other term is present, because every $1/\tau_i > 0$.

The boundary case $E = 0$ is pure exponential decay to zero. For a general differentiable loss law $L(m)$ with $E = L(m_{\mathrm{ss}}) > 0$ at a burden $m_{\mathrm{ss}} > 0$, burden over loss $m_{\mathrm{ss}}/E$ is still a lifetime, and when $L'(m_{\mathrm{ss}}) > 0$ small perturbations decay with e-folding time $1/L'(m_{\mathrm{ss}})$. The two coincide exactly when $L'(m_{\mathrm{ss}}) = L(m_{\mathrm{ss}})/m_{\mathrm{ss}}$, which first-order losses satisfy at every equilibrium and nonlinear losses only at special points. For a quadratic loss $L(m) = am^2$ with $a > 0$, for instance, $1/L'(m_{\mathrm{ss}}) = m_{\mathrm{ss}}/(2E)$, half the burden lifetime.

## Depends on

- [Consumption under first-order decay equals the drop in concentration](../../../../Chemistry/chemical-kinetics/first-order-decay-kinetics/first-order-decay-consumption.md)
- [Explicit relaxation solution of the one-box energy balance](../../../atmosphere-and-climate/two-box-climate-response/scalar-relaxation.md)

## Proof depends on

- [Explicit relaxation solution of the one-box energy balance](../../../atmosphere-and-climate/two-box-climate-response/scalar-relaxation.md)

## Sources

- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 3.1; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)
