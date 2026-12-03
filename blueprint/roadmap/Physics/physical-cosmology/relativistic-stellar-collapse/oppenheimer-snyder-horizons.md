# Event horizon and apparent horizon of Oppenheimer–Snyder collapse

In Oppenheimer–Snyder collapse the event horizon is a null hypersurface that forms at the centre of the dust while the surface is still at areal radius $9M/2$, and grows to meet the surface exactly when it reaches $2M$. The apparent horizon instead appears at the surface at that moment and moves inward.

Use [the Oppenheimer–Snyder model](oppenheimer-snyder-dust-collapse.md) with mass $M > 0$, comoving radius $R_b$, scale factor $a(\tau) = (1 - \tau/\tau_c)^{2/3}$ on $\tau < \tau_c$, and the surface crossing time $\tau_H$ of [the surface-clock page](oppenheimer-snyder-surface-clocks.md); $G = c = 1$. Inside the dust put $\eta(\tau) = \int_0^\tau d\sigma/a(\sigma) = 3\tau_c\big(1 - (1 - \tau/\tau_c)^{1/3}\big)$, so radial light rays satisfy $dR = \pm d\eta$, and put $\eta_0 = \eta(\tau_H) - R_b$ and $\tau_0 = \eta^{-1}(\eta_0)$. Let $\mathscr I^+$ be future null infinity of the asymptotically flat end and $\mathcal H = \partial J^-(\mathscr I^+)$ the event horizon of the glued spacetime.

1. **Event horizon.** $\mathcal H$ is the union of the future horizon $U = 0$ of the exterior, for events at or after the surface's crossing, and the interior outgoing light cone $\{R = \eta(\tau) - \eta_0,\ \tau_0 \le \tau \le \tau_H\}$ from the centre. It forms at the centre at $\tau_0$, when the surface has areal radius $r_b(\tau_0) = 9M/2$, equivalently $\tau_c - \tau_0 = 9M/2$; inside the dust its areal radius $a(\tau)\big(\eta(\tau) - \eta_0\big)$ increases strictly from $0$ to $2M$.
2. **Last signals.** A dust shell of comoving radius $R \le R_b$ crosses $\mathcal H$ at $\tau_{\mathcal H}(R) = \eta^{-1}(\eta_0 + R)$; radially outgoing light it emits before $\tau_{\mathcal H}(R)$ reaches $\mathscr I^+$, and no light it emits at or after $\tau_{\mathcal H}(R)$ does. For the surface, $\tau_{\mathcal H}(R_b) = \tau_H$.
3. **Apparent horizon.** A round sphere of areal radius $r$ in the dust at time $\tau$ is trapped exactly when $r > \frac32(\tau_c - \tau)$, equivalently $2m > r$ with $m = \frac{4\pi}{3}\rho r^3$. Trapped round spheres of the dust exist only for $\tau > \tau_H$, and in the exterior only at $r < 2M$, to the future of the surface's crossing. Their inner boundary in the dust is $r_{\mathrm{AH}}(\tau) = \frac32(\tau_c - \tau)$: the trapped round spheres of the dust at time $\tau$ are those with $r_{\mathrm{AH}}(\tau) < r \le r_b(\tau)$. $r_{\mathrm{AH}}$ equals $2M$ at $\tau_H$ and decreases to $0$ as $\tau \to \tau_c$. For $\tau_0 < \tau < \tau_H$ the event horizon already passes through the dust while no round sphere of the dust is trapped.

## Depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Comoving and Schwarzschild clocks on the Oppenheimer–Snyder surface](oppenheimer-snyder-surface-clocks.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)

## Proof depends on

- [Oppenheimer–Snyder model of homogeneous dust collapse](oppenheimer-snyder-dust-collapse.md)
- [Comoving and Schwarzschild clocks on the Oppenheimer–Snyder surface](oppenheimer-snyder-surface-clocks.md)
- [Kruskal–Szekeres coordinates](../black-holes/kruskal-szekeres-coordinates.md)

## Expansion

The computations are short once the global objects exist: with $s = (1 - \tau/\tau_c)^{1/3}$, $a = s^2$ and $\eta = 3\tau_c(1 - s)$, the ray reaching the surface at $s_H = (2M/R_b)^{1/2}$ left the centre at $s_0 = \frac32 s_H$, so $r_b(\tau_0) = \frac94 R_b s_H^2 = 9M/2$. Part 3 follows from the expansion of outgoing radial light rays, proportional to $1 + \dot a R$ in the dust, which is negative exactly when $r > \frac32(\tau_c - \tau)$. In the notation of Blau, §32.12, with $\tau$ shifted so that collapse ends at $0$, these are the surface $R(\tau) = (9M/2)^{1/3}(-\tau)^{2/3}$, the apparent horizon $r_{\mathrm{ah}} = -3\tau/2$ and the event horizon $r_{\mathrm{eh}} = 3\tau + 3R(\tau)$, which starts at the centre at $\tau = -9M/2$ (his Eqs. (32.187) and (32.190)).

The last escaping radial ray is defined causally, not by a divergence of any chosen interior time coordinate.

This node is not ready: the event horizon is a global, teleological object, and stating part 1 needs the following prerequisites as pages. A good expansion adds:

1. **Conformal compactification and $\mathscr I^+$** for the glued spacetime, using the Kruskal–Szekeres extension of the exterior and the conformal flatness of the dust interior, with the Penrose diagram of the collapse.
2. **Causal pasts and achronal boundaries**, and the definition of the event horizon as $\partial J^-(\mathscr I^+)$, for a metric that is only $C^{1,1}$ across the dust surface (the density jumps there), with the causality theory valid at that regularity.
3. **Trapped surfaces and null expansions** of round spheres, and the apparent horizon as the boundary of the trapped region, for part 3.
4. **The historical coordinate transformation**, as a separate comparison between interior coordinate time, proper time and the causal definition of the event horizon.

What the page deliberately does not state: that anything happens at $r = 0$ "at a finite Schwarzschild time", or that the event horizon is the surface's worldline. The dust density diverges as $\tau \to \tau_c$ along every comoving worldline, a statement in comoving time; whether the spacetime is geodesically incomplete there is the subject of the singularity theorems, a separate result.

Observational limit. An event horizon cannot be confirmed by observations made in finite time; very-long-baseline images of black-hole shadows and the absence of surface emission constrain compactness and are consistent with horizons, without measuring $\mathcal H$ itself.

## Sources

- J. R. Oppenheimer and H. Snyder, "On Continued Gravitational Contraction", *Physical Review* 56 (1939), 455–459, Section II (the pressure-free solution). [doi:10.1103/PhysRev.56.455](https://doi.org/10.1103/PhysRev.56.455)
- Y. Kanai, M. Siino and A. Hosoya, "Gravitational collapse in Painlevé–Gullstrand coordinates", *Progress of Theoretical Physics* 125 (2011), 1053–1065, arXiv:1008.0470v1, Section III C and Fig. 1 (event horizon $r = 3t + 3R(t)$ emerging from the centre at comoving time $9M/2$ before the end of collapse; apparent horizon $r = -3t/2$, with the trapped region $r > -3t/2$ outside it). [arXiv:1008.0470v1](https://arxiv.org/abs/1008.0470v1)
- M. Blau, [*Lecture Notes on General Relativity*](http://www.blau.itp.unibe.ch/newlecturesGR.pdf), University of Bern (version of 24 November 2026), §32.12, Eqs. (32.171)–(32.193): radial light rays in the dust, the apparent horizon $r_{\mathrm{ah}} = -3\tau/2$ with trapped spheres for $r > r_{\mathrm{ah}}$, the event horizon $r_{\mathrm{eh}} = 3\tau + 3R(\tau)$ starting at $\tau = -9m/2$, and both equal to $2m$ at $\tau = -4m/3$.
- The Event Horizon Telescope Collaboration, "First M87 Event Horizon Telescope Results. I. The Shadow of the Supermassive Black Hole", *The Astrophysical Journal Letters* 875 (2019), L1, arXiv:1906.11238v1. [doi:10.3847/2041-8213/ab0ec7](https://doi.org/10.3847/2041-8213/ab0ec7)
