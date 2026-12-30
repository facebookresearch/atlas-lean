# Stationary density with finite current cost

For the [feedback model](model-parameters.md), a stationary density $P^{(s)}$ on a region $U\subseteq\mathbb R^2$ consists of a real profile $P(a,m)=P^{(s)}(a,m)$ on the activity and control plane with these conditions:

- $U$ is a Borel set and $P$ is strictly positive throughout $U$.
- The constant-in-time profile is a [density evolution](density-evolution.md): it is normalized on $U$ and solves the stationary Fokker–Planck equation on the interior, which covers $U$ up to a null set.
- With [currents](probability-currents.md) $J_a,J_m$ and diffusivities $\Delta_a,\Delta_m$, the sum $J_a^2/(\Delta_a P)+J_m^2/(\Delta_m P)$ is Lebesgue integrable on $U$.

Positivity and finite current cost are conventions for evaluating dissipation. No finite first activity moment is required.

## Sources

- Ganhui Lan, Pablo Sartori, Silke Neumann, Victor Sourjik and Yuhai Tu, "The energy–speed–accuracy trade-off in sensory adaptation", *Nature Physics* 8(5) (2012), 422–428, <https://doi.org/10.1038/nphys2276>. Cited from the authors' manuscript in PubMed Central (PMC3378065), whose header identifies the final edited publication: equations (1)–(6), the definitions of $\langle a \rangle$ and $\varepsilon$ and the text between them, and the Methods section "A specific case of G(s, m)".
