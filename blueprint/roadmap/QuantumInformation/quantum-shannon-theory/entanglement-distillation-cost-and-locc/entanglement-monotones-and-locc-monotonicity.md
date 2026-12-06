# Entanglement monotones, LOCC monotonicity and asymptotic continuity

An entanglement measure $E$ on bipartite quantum states is an entanglement monotone if it vanishes on separable states and is nonincreasing under LOCC channels (strongly, on average under selective LOCC instruments); a monotone may further be normalized and asymptotically continuous.

Let $E$ be a family of functions assigning a real number $E(\rho_{AB}) \ge 0$ to every density operator $\rho_{AB}$ on finite-dimensional bipartite Hilbert spaces $\mathcal{H}_A \otimes \mathcal{H}_B$ ($d_A, d_B \ge 1$).

**(1) Entanglement monotone axioms.** (Vidal 2000, Section 2; Horodecki et al. 2009, Section XV) Call $E$ an *entanglement monotone* if: (a) $E(\rho) = 0$ for every separable state $\rho$; and (b) $E(\Lambda(\rho)) \le E(\rho)$ for every LOCC channel $\Lambda$ (in particular, $E$ is invariant under local unitaries $U_A \otimes U_B$). Call $E$ a *strong entanglement monotone* if, for every selective LOCC instrument outputting state $\sigma_k = \mathcal{M}_k(\rho)/p_k$ with probability $p_k = \operatorname{Tr}(\mathcal{M}_k(\rho)) > 0$,

$$
\sum_{k : p_k > 0} p_k\, E(\sigma_k) \le E(\rho).
$$

**(2) Normalization and asymptotic continuity.** Call $E$ *normalized* if $E(|\Phi_d\rangle\langle\Phi_d|) = \log_2 d$ for every $d \ge 1$, and *asymptotically continuous* if for all sequences of states $\rho_n, \sigma_n$ on spaces of dimension $d_n = d_{A,n} d_{B,n} \ge 2$ with $\frac{1}{2}\|\rho_n - \sigma_n\|_1 \to 0$,

$$
\lim_{n \to \infty} \frac{\bigl|E(\rho_n) - E(\sigma_n)\bigr|}{\log_2 d_n} = 0.
$$

Every convex strong entanglement monotone satisfies deterministic LOCC monotonicity $E(\sum_k p_k \sigma_k) \le \sum_k p_k E(\sigma_k) \le E(\rho)$.

## Depends on

- [Separable states: convexity, entangled mixed states and Schmidt rank one](../../quantum-states-distances-and-entropy/remaining-clauses-of-separable-states.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Sources

- G. Vidal, *Entanglement monotones*, J. Mod. Opt. 47 (2000), 355–376, Section 2. <https://doi.org/10.1080/09500340008244048>
- R. Horodecki, P. Horodecki, M. Horodecki and K. Horodecki, *Quantum entanglement*, Rev. Mod. Phys. 81 (2009), 865–942, Section XV. <https://doi.org/10.1103/RevModPhys.81.865>
