# Programmed T-cell expansion and asymptotic memory scaling

In the programmed-proliferation T-cell model with fixed expansion duration $T_{\mathrm{on}}$ followed by contraction and irreversible memory conversion, peak effector abundance scales exponentially with $T_{\mathrm{on}}$ and the resulting memory pool is a fixed fraction of the effector peak.

**Theorem.** Fix expansion duration $T_{\mathrm{on}} > 0$, initial naive-precursor pool $E_0 > 0$, net expansion rate $\rho > 0$ on $[0, T_{\mathrm{on}})$, post-expansion apoptotic rate $\delta_E > 0$, and effector-to-memory conversion rate $f_M > 0$ on $[T_{\mathrm{on}}, \infty)$ with zero memory loss ($\delta_M = 0$). Let $(E, M)$ solve the piecewise-linear **programmed expansion–contraction system**

$$\dot{E} = \rho E, \quad \dot{M} = 0 \quad (0 \le t < T_{\mathrm{on}}); \qquad \dot{E} = -(\delta_E + f_M) E, \quad \dot{M} = f_M E \quad (t \ge T_{\mathrm{on}}),$$

with $E(0) = E_0$, $M(0) = 0$, and continuity of $(E, M)$ at $t = T_{\mathrm{on}}$.

**1. (Exponential peak expansion.)** $E$ achieves its unique global maximum at $t = T_{\mathrm{on}}$ with peak $E_{\mathrm{peak}} = E(T_{\mathrm{on}}) = E_0 e^{\rho T_{\mathrm{on}}}$.

**2. (Exact contraction trajectory and memory pool size.)** For all $t \ge T_{\mathrm{on}}$,

$$E(t) = E_{\mathrm{peak}}\,e^{-(\delta_E + f_M)(t - T_{\mathrm{on}})}, \qquad M(t) = \frac{f_M}{\delta_E + f_M}\,E_{\mathrm{peak}}\,\Bigl(1 - e^{-(\delta_E + f_M)(t - T_{\mathrm{on}})}\Bigr),$$

so as $t \to \infty$, $E(t) \to 0$ and the asymptotic memory pool satisfies

$$M(\infty) = \frac{f_M}{\delta_E + f_M}\,E_{\mathrm{peak}} = \frac{f_M}{\delta_E + f_M}\,E_0\,e^{\rho T_{\mathrm{on}}}.$$

**Proof sketch.** Solving $\dot{E} = \rho E$ on $[0, T_{\mathrm{on}}]$ gives $E(t) = E_0 e^{\rho t}$, strictly increasing to $E_{\mathrm{peak}} = E_0 e^{\rho T_{\mathrm{on}}}$ while $M(t) = 0$. For $t \ge T_{\mathrm{on}}$, $\dot{E} = -(\delta_E + f_M) E$ solves uniquely to $E_{\mathrm{peak}} e^{-(\delta_E + f_M)(t - T_{\mathrm{on}})}$, strictly decreasing to $0$, and integrating $\dot{M} = f_M E$ from $T_{\mathrm{on}}$ to $t$ yields the closed form for $M(t)$ and its limit $M(\infty) = \frac{f_M}{\delta_E + f_M} E_{\mathrm{peak}}$.

## Depends on

None.

## Proof depends on

- [Duhamel's formula (variation of constants)](../../../../Analysis/ordinary-differential-equations/duhamel-variation-of-constants.md)

## Sources

- R. J. De Boer, D. Homann, and A. S. Perelson, "Different dynamics of $\mathrm{CD4}^+$ and $\mathrm{CD8}^+$ T cell responses during and after acute lymphocytic choriomeningitis virus infection", *Journal of Immunology* 171(8) (2003), 3928–3935 (piecewise exponential expansion, contraction, and memory-pool scaling), <https://doi.org/10.4049/jimmunol.171.8.3928>.
- R. Antia, V. V. Ganusov, and R. Ahmed, "The role of models in understanding $\mathrm{CD8}^+$ T-cell memory", *Nature Reviews Immunology* 5(2) (2005), 101–111, <https://doi.org/10.1038/nri1550>.
