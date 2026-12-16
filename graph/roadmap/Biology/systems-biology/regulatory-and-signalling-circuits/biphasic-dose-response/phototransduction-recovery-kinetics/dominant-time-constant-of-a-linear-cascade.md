# Dominant time constant of a linear cascade

Let $n \ge 1$, let $a_1 > a_2 > \cdots > a_n$ be real numbers and $C \ne 0$ a real number, and let

$$e^*(t) = C \sum_{i=1}^{n} \frac{e^{-a_i t}}{\prod_{j \ne i}(a_j - a_i)}, \qquad C' = \frac{C}{\prod_{j < n}(a_j - a_n)} .$$

**Theorem.** As $t \to \infty$, the term with the smallest rate $a_n$ dominates: the ratio $e^*(t)\big/\big(C' e^{-a_n t}\big)$ tends to $1$. Equivalently, for every $\delta > 0$ there is a time $T_\delta$ such that for $t > T_\delta$,

$$e^*(t) = C' e^{-a_n t}\,\big(1 + \varepsilon(t)\big), \qquad |\varepsilon(t)| < \delta .$$

## Remarks

The source's claims beyond the statement above. Nikonov, Engheta and Pugh consider $n$ first-order low-pass filters in series, where filter $i$ answers a unit impulse with $C_i e^{-t/\tau_i}$ for $t \ge 0$ and $\tau_1 < \cdots < \tau_n$. With $a_i = 1/\tau_i$ and $C = C_1 \cdots C_n$, they write the impulse response of the series, which is the convolution of the responses of the filters, as the combination of the $n$ exponentials $e^{-a_i t}$ displayed above (Appendix I, Eqs. A2.1 to A2.3, citing Jaeger's text on the Laplace transformation), so that at long times its decay is set by the slowest filter, of time constant $\tau_n$ (Theorem 2 and Eq. A2.4). Their Theorem 3 adds that, when the rate of cGMP synthesis is held constant, the recovery curves after saturating flashes obey recovery translation invariance: past some time they shift along the time axis by the dominant time constant of the linear reactions up to the effector for each e-fold increase in flash strength.

## Sources

- S. Nikonov, N. Engheta, E. N. Pugh Jr., "Kinetics of recovery of the dark-adapted salamander rod photoresponse", Journal of General Physiology 111(1) (1998) 7–37, Theorem 2, Theorem 3, and Appendix I (Eqs. A2.1–A2.4), <https://doi.org/10.1085/jgp.111.1.7>, PMCID PMC1887775.
- The statement as a limit for arbitrary strictly decreasing real rates and $C \ne 0$ is derived here; proved in the linked Lean declaration.
