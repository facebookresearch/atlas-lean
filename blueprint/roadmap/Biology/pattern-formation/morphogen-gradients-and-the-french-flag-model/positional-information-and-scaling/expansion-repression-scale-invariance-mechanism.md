# Expansion–repression feedback and approximate scaling of morphogen gradients

In the Ben-Zvi–Barkai expansion–repression model on an embryo of length $L$, a rapidly diffusing expander that is repressed by the morphogen and lowers its degradation pins the distal morphogen level at the repression threshold, so that the morphogen's steady-state length scale is, to a good approximation, proportional to $L$.

**Setting.** A morphogen $M(x)$ on $[0, L]$ obeys the diffusion equation with diffusivity $D_M > 0$ and a constant flux $\eta_M$ at the origin $x = 0$, and is degraded at a rate that decreases with the concentration of an expander $E$. The expander diffuses rapidly and is stable, and its production is repressed where the morphogen exceeds a threshold $T_{\mathrm{rep}}$.

**Mechanism (Ben-Zvi and Barkai).** At steady state, expander accumulates until the morphogen level at the far end is pinned at the repression threshold, $M(L) \approx T_{\mathrm{rep}}$. In the approximation $L \gg \lambda$, where $\lambda$ is the morphogen's decay length, the steady-state length scale $\lambda$ is, to a good approximation, proportional to the system size $L$. The scaling is not exact, because the effective production rate may still depend on $\lambda$ and hence on $L$; perfect scaling occurs only in systems that are insensitive to the morphogen production rate.

## Depends on

- [Steady-state exponential morphogen profile](../profile.md)

## Proof depends on

- [Steady-state exponential morphogen profile](../profile.md)

## Sources

- D. Ben-Zvi and N. Barkai, "Scaling of morphogen gradients by an expansion-repression integral feedback control", *Proceedings of the National Academy of Sciences* 107(15) (2010), 6924–6929, Sec. "Results" and SI Appendix. <https://doi.org/10.1073/pnas.0912734107>
