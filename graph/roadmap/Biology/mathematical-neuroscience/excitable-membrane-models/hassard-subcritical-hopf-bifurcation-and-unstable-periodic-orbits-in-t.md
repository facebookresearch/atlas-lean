# Subcritical Hopf bifurcation in the space-clamped Hodgkin–Huxley equations

For the space-clamped Hodgkin–Huxley equations with the [standard squid-axon parameters and a constant applied current $I$](../hodgkin-huxley-equilibria-under-an-applied-curre/squid-i.md), the equilibrium undergoes a Hopf bifurcation at $I \approx 9.78$ (in the units of the model). For these parameters an [equilibrium exists for every applied current](../hodgkin-huxley-equilibria-under-an-applied-curre/exists-equilibrium.md), and the [equilibrium branch first stops being Hurwitz at a spectral Hopf candidate](../hodgkin-huxley-equilibria-under-an-applied-curre/exists-spectral-hopf-candidate.md). Guckenheimer and Oliva (2002, Section 2), recalling the numerical studies of Rinzel and Miller and of Hassard, report that this bifurcation is subcritical: a family of unstable periodic orbits collapses onto the equilibrium at the bifurcation, and, followed by numerical continuation as $I$ decreases, this family passes three saddle-node bifurcations of periodic orbits, the third of which joins it to a family of stable periodic orbits. Hence the model has a range of currents in which a stable rest state coexists with stable repetitive firing. The direction of the bifurcation rests on computation: a statement with explicit error control for these parameter values, such as a validated sign of the first Lyapunov coefficient, is the target of the Expansion.

## Depends on

- [Squid giant axon parameters with applied current I](../hodgkin-huxley-equilibria-under-an-applied-curre/squid-i.md)
- [Existence of an equilibrium for every applied current](../hodgkin-huxley-equilibria-under-an-applied-curre/exists-equilibrium.md)
- [Squid branch first stops being Hurwitz at a spectral Hopf candidate](../hodgkin-huxley-equilibria-under-an-applied-curre/exists-spectral-hopf-candidate.md)
- [Hodgkin–Huxley vector field](../hodgkin-huxley-model/field.md)
- [Equilibria at a given current and the steady-state current–voltage relation](../hodgkin-huxley-equilibria-under-an-applied-curre/field-squid-i-eq-zero-iff.md)

## Proof depends on

- [A narrow bracket for the first squid Hopf candidate](squid-hopf-bracket.md)
- [Transverse crossing on the squid equilibrium curve](squid-hopf-crossing.md)
- [Positive first Lyapunov coefficient at the squid Hopf crossing](squid-hopf-lyapunov.md)

## Expansion

1. State the local Hopf theorem for the four-dimensional system and the resulting branch of unstable periodic orbits on the lower-current side of the crossing.
2. State separately the three saddle-node bifurcations encountered along this branch, the connection to the stable periodic orbits and the interval of coexistence with a stable equilibrium.

The [slow traveling pulse of the Hodgkin–Huxley equations](../../pattern-formation/slow-traveling-pulse-of-the-hodgkin-huxley-equations.md) is background only.

## Sources

- W. Zhang, V. Kirk, J. Sneyd and M. Wechselberger, [*Changes in the criticality of Hopf bifurcations due to certain model reduction techniques in systems with multiple timescales*](https://pmc.ncbi.nlm.nih.gov/articles/PMC3520151/), Journal of Mathematical Neuroscience 1 (2011), article 9, §2.1, discussion after (10), for the subcritical bifurcation reported at $I\approx 9.8$ in the full model (9), and §3.1, (11)–(13) and the following paragraph, for the coefficient convention and instability of the bifurcating cycles.
- J. Guckenheimer and R. A. Oliva, Chaos in the Hodgkin–Huxley model, SIAM J. Appl. Dyn. Syst. 1 (2002), 105–114, Sections 1–2. <https://doi.org/10.1137/s1111111101394040>
- Original result: B. Hassard, Bifurcation of periodic solutions of the Hodgkin–Huxley model for the squid giant axon, J. Theor. Biol. 71 (1978), 401–420. <https://doi.org/10.1016/0022-5193(78)90168-6> The subcriticality of the bifurcation follows Guckenheimer and Oliva (2002, Section 2).
