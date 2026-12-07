# Distillable entanglement, entanglement cost and extremal monotone bounds

Distillable entanglement $E_D(\rho)$ and entanglement cost $E_C(\rho)$ are the optimal asymptotic LOCC rates for extracting ebits from $\rho^{\otimes n}$ and diluting ebits into $\rho^{\otimes n}$; every function satisfying the Horodeckis' postulates lies between $E_D$ and the regularized entanglement of formation, and $E_D \le E_{\mathrm{sq}} \le E_C$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions $d_A = \dim \mathcal{H}_A \ge 1$ and $d_B = \dim \mathcal{H}_B \ge 1$, and let $\rho$ be a density operator on $\mathcal{H}_A \otimes \mathcal{H}_B$. Denote by $\Phi_M = |\Phi_M\rangle\langle\Phi_M|$ the maximally entangled state of Schmidt rank $M \ge 1$.

**(1) Operational definitions of $E_D$ and $E_C$.** (Hayden–Horodecki–Terhal 2001, Section 2; Horodecki et al. 2009, Section XV.B; Wilde 2017, Section 24.9)
- The *distillable entanglement* $E_D(\rho)$ (in ebits per copy) is the supremum of rates $R \ge 0$ for which there exist LOCC channels $\Lambda_n : \mathcal{L}((\mathcal{H}_A \otimes \mathcal{H}_B)^{\otimes n}) \to \mathcal{L}(\mathbb{C}^{M_n} \otimes \mathbb{C}^{M_n})$ with $M_n = 2^{\lfloor R n \rfloor}$ such that $\lim_{n \to \infty} \frac{1}{2}\|\Lambda_n(\rho^{\otimes n}) - \Phi_{M_n}\|_1 = 0$.
- The *entanglement cost* $E_C(\rho)$ (in ebits per copy) is the infimum of rates $R \ge 0$ for which there exist LOCC channels $\Gamma_n : \mathcal{L}(\mathbb{C}^{K_n} \otimes \mathbb{C}^{K_n}) \to \mathcal{L}((\mathcal{H}_A \otimes \mathcal{H}_B)^{\otimes n})$ with $K_n = 2^{\lceil R n \rceil}$ such that $\lim_{n \to \infty} \frac{1}{2}\|\Gamma_n(\Phi_{K_n}) - \rho^{\otimes n}\|_1 = 0$.

**(2) Extremal monotone sandwich and squashed-entanglement bound.** (Horodecki–Horodecki–Horodecki 2000, Theorem 1 with postulates 1–3 and Eq. (7); Christandl–Winter 2004, Propositions 5 and 10) Let $E$ be a function on bipartite states satisfying:

- (1a) non-negativity: $E(\rho) \ge 0$;
- (1b) vanishing on separable states: $E(\rho) = 0$ if $\rho$ is separable;
- (1c) normalization: $E(|\psi^+\rangle\langle\psi^+|) = 1$ for $\psi^+ = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$;
- (2a) monotonicity under local operations: if either party performs an operation leading to the state $\sigma_i$ with probability $p_i$, then $E(\rho) \ge \sum_i p_i E(\sigma_i)$;
- (2b) convexity: $E(\sum_i p_i \rho_i) \le \sum_i p_i E(\rho_i)$;
- (3a) partial additivity: $E(\rho^{\otimes n}) = n E(\rho)$;
- (3b) continuity: if $\langle \psi^{\otimes n} | \rho_n | \psi^{\otimes n} \rangle \to 1$ as $n \to \infty$ for a pure state $\psi$ and joint states $\rho_n$ of $n$ pairs, then $\frac{1}{n} |E(\psi^{\otimes n}) - E(\rho_n)| \to 0$.

Then for every state $\rho$,

$$
E_D(\rho) \le E(\rho) \le E_F^\infty(\rho),
$$

where $E_F^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E_F(\rho^{\otimes n})$ is the regularized entanglement of formation, $E_F(\rho) = \min \sum_i p_i S(\operatorname{Tr}_B |\psi_i\rangle\langle\psi_i|)$ over decompositions $\rho = \sum_i p_i |\psi_i\rangle\langle\psi_i|$ (Eq. (2) and the definition after it).

Squashed entanglement $E_{\mathrm{sq}}$ obeys $E_D(\rho) \le E_{\mathrm{sq}}(\rho) \le E_C(\rho)$ for every bipartite state $\rho$, and $0 \le E_D(\rho) \le E_C(\rho) \le \min(\log_2 d_A, \log_2 d_B)$.

## Depends on

- [Von Neumann entropy and Holevo information](../classical-quantum-information/von-neumann-entropy-and-holevo-information.md)
- [Local operations and classical communication (LOCC) and separable operations](local-operations-and-classical-communication-locc.md)
- [Entanglement monotones, LOCC monotonicity and asymptotic continuity](entanglement-monotones-and-locc-monotonicity.md)
- [Squashed entanglement: additivity, monogamy and faithfulness](squashed-entanglement.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)
- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)

## Proof depends on

- [Entanglement monotones, LOCC monotonicity and asymptotic continuity](entanglement-monotones-and-locc-monotonicity.md)
- [Squashed entanglement: additivity, monogamy and faithfulness](squashed-entanglement.md)

## Sources

- P. M. Hayden, M. Horodecki and B. M. Terhal, *The asymptotic entanglement cost of preparing a quantum state*, J. Phys. A: Math. Gen. 34 (2001), 6891–6898, Section 2. <https://doi.org/10.1088/0305-4470/34/35/314>
- R. Horodecki, P. Horodecki, M. Horodecki and K. Horodecki, *Quantum entanglement*, Rev. Mod. Phys. 81 (2009), 865–942, Section XV.B. <https://doi.org/10.1103/RevModPhys.81.865>
- M. Christandl and A. Winter, *"Squashed entanglement": an additive entanglement measure*, J. Math. Phys. 45 (2004), 829–840, Propositions 5 and 10. <https://doi.org/10.1063/1.1643788>
- M. M. Wilde, *Quantum Information Theory* (2nd ed.), Cambridge University Press, 2017, Section 24.9. <https://doi.org/10.1017/9781316809976>
- M. Horodecki, P. Horodecki and R. Horodecki, *Limits for entanglement measures*, Phys. Rev. Lett. 84 (2000), 2014–2017, postulates 1–3 and Theorem 1, Eq. (7). <https://doi.org/10.1103/PhysRevLett.84.2014>
