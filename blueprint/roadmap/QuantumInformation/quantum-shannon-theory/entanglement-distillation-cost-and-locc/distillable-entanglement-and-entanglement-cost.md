# Distillable entanglement, entanglement cost and extremal monotone bounds

Distillable entanglement $E_D(\rho)$ and entanglement cost $E_C(\rho)$ are the optimal asymptotic LOCC rates for extracting ebits from $\rho^{\otimes n}$ and diluting ebits into $\rho^{\otimes n}$; every LOCC-monotone, convex, asymptotically continuous, normalized and partially additive function lies between them, and in particular $E_D \le E_{\mathrm{sq}} \le E_C$.

Let $\mathcal{H}_A, \mathcal{H}_B$ be finite-dimensional complex Hilbert spaces of positive dimensions $d_A = \dim \mathcal{H}_A \ge 1$ and $d_B = \dim \mathcal{H}_B \ge 1$, and let $\rho$ be a density operator on $\mathcal{H}_A \otimes \mathcal{H}_B$. Denote by $\Phi_M = |\Phi_M\rangle\langle\Phi_M|$ the maximally entangled state of Schmidt rank $M \ge 1$.

**(1) Operational definitions of $E_D$ and $E_C$.** (Hayden–Horodecki–Terhal 2001, Section 2; Horodecki et al. 2009, Section XV.B; Wilde 2017, Section 24.9)
- The *distillable entanglement* $E_D(\rho)$ (in ebits per copy) is the supremum of rates $R \ge 0$ for which there exist LOCC channels $\Lambda_n : \mathcal{L}((\mathcal{H}_A \otimes \mathcal{H}_B)^{\otimes n}) \to \mathcal{L}(\mathbb{C}^{M_n} \otimes \mathbb{C}^{M_n})$ with $M_n = 2^{\lfloor R n \rfloor}$ such that $\lim_{n \to \infty} \frac{1}{2}\|\Lambda_n(\rho^{\otimes n}) - \Phi_{M_n}\|_1 = 0$.
- The *entanglement cost* $E_C(\rho)$ (in ebits per copy) is the infimum of rates $R \ge 0$ for which there exist LOCC channels $\Gamma_n : \mathcal{L}(\mathbb{C}^{K_n} \otimes \mathbb{C}^{K_n}) \to \mathcal{L}((\mathcal{H}_A \otimes \mathcal{H}_B)^{\otimes n})$ with $K_n = 2^{\lceil R n \rceil}$ such that $\lim_{n \to \infty} \frac{1}{2}\|\Gamma_n(\Phi_{K_n}) - \rho^{\otimes n}\|_1 = 0$.

**(2) Extremal monotone sandwich and squashed-entanglement bound.** (Horodecki–Horodecki–Horodecki 2000; Christandl–Winter 2004, Propositions 5 and 10) Every function $E$ on bipartite states that is nonincreasing under LOCC, convex, asymptotically continuous, normalized and partially additive, $E(\rho^{\otimes n}) = n E(\rho)$ for all $n \ge 1$, satisfies

$$
E_D(\rho) \le E(\rho) \le E_C(\rho).
$$

Squashed entanglement $E_{\mathrm{sq}}$ obeys $E_D(\rho) \le E_{\mathrm{sq}}(\rho) \le E_C(\rho)$ for every bipartite state $\rho$, and $0 \le E_D(\rho) \le E_C(\rho) \le \min(\log_2 d_A, \log_2 d_B)$.

## Expansion

A variant, derived here and not stated in the cited sources: every normalized, asymptotically continuous entanglement monotone $E$ whose regularization $E^\infty(\rho) = \lim_{n \to \infty} \frac{1}{n} E(\rho^{\otimes n})$ exists satisfies $E_D(\rho) \le E^\infty(\rho) \le E_C(\rho)$. For any achievable distillation protocol $\Lambda_n(\rho^{\otimes n}) \approx \Phi_{M_n}$ with trace-distance error $\varepsilon_n \to 0$, LOCC monotonicity and asymptotic continuity of $E$ yield $\frac{1}{n} E(\rho^{\otimes n}) \ge \frac{1}{n} E(\Lambda_n(\rho^{\otimes n})) = \frac{1}{n} E(\Phi_{M_n}) - o(1) = R - o(1)$, giving $E_D(\rho) \le E^\infty(\rho)$. Symmetrically, for any dilution protocol $\Gamma_n(\Phi_{K_n}) \approx \rho^{\otimes n}$, LOCC monotonicity and asymptotic continuity give $R + o(1) = \frac{1}{n} E(\Phi_{K_n}) \ge \frac{1}{n} E(\Gamma_n(\Phi_{K_n})) = \frac{1}{n} E(\rho^{\otimes n}) - o(1)$, yielding $E^\infty(\rho) \le E_C(\rho)$. Specializing to $E = E_{\mathrm{sq}}$, whose additivity gives $E_{\mathrm{sq}}^\infty = E_{\mathrm{sq}}$, recovers $E_D \le E_{\mathrm{sq}} \le E_C$.

## Depends on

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
- M. Horodecki, P. Horodecki and R. Horodecki, *Limits for entanglement measures*, Phys. Rev. Lett. 84 (2000), 2014–2017. <https://doi.org/10.1103/PhysRevLett.84.2014>
