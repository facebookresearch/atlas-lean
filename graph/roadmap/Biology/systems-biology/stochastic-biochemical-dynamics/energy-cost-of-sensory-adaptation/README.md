# Energy cost of sensory adaptation

A Langevin model of adaptive negative feedback, with its probability currents and energy dissipation rate.

At a fixed stimulus $s$, the output activity $a$ has target $a_0$, and $m$ is the slower control variable. The feedback parameter $\beta$ enters the control drift $F_m$. The Langevin equations describe random trajectories, while the Fokker–Planck equation specifies how a density evolves.

- [Parameters of the Langevin feedback model](model-parameters.md)
- [Activity and control drifts](feedback-drift.md)
- [Adapted state of the noise-free dynamics](adapted-state.md)
- [Detailed balance and the feedback parameter](detailed-balance.md)
- [Langevin equations for adaptive feedback](langevin-equations.md)
- [Activity and control probability currents](probability-currents.md)
- [Fokker–Planck evolution of the density](density-evolution.md)
- [Stationary density with finite current cost](stationary-density.md)
- [Stationary energy dissipation rate](stationary-dissipation-rate.md)
- [Mean activity](mean-activity.md)
- [Relative adaptation error](relative-adaptation-error.md)

## Remarks

The source's claims beyond the statement above.

For $\beta = 0$ the source calls the model an equilibrium model: the drift then satisfies the detailed-balance condition $\Delta_m\, \partial_m F_a = \Delta_a\, \partial_a F_m$. For $\beta \ne 0$ the source calls the model nonequilibrium. For $\beta = 1$, $F_m = -\omega_m (a - a_0)$.

**A specific realization.** In its Methods, the source specifies a realization of the model: it takes $G(s, m) = 1/[1 + (s/K_d(m))^H]$ with $K_d(m) = K_0 e^{2m}$, $K_0 = 1$ and $H = 1$, and solves the Fokker–Planck equation on $0 \le a \le 1$, $0 \le m \le 4$ with the no-flux boundary conditions $J_m = 0$ at $m = 0, 4$ and $J_a = 0$ at $a = 0, 1$, with $\omega_m = 5$, $\omega_a = 50$ and $a_0 = 0.5$. The noise levels it quotes for this realization are not stated here. This domain and boundary convention belong to that realization, not to the model above.

The source's energy–speed–accuracy relation, its equation (7), is obtained for $\beta = 1$ by an approximate separation of the fast and slow variables, and is checked numerically in a detailed chemoreceptor model and against experiments; it is not stated here.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
