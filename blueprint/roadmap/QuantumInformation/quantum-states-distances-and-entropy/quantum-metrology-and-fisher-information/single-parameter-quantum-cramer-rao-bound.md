# Single-parameter quantum Cramér–Rao bound

For a smooth state family $\rho_\theta$, every POVM $\{E_x\}$ satisfies $F_{\mathrm{cl}}(\{E_x\}; \rho_\theta) \le F_Q(\rho_\theta)$, so every locally unbiased estimator $\hat{\theta}$ from $M \ge 1$ copies obeys the quantum Cramér–Rao bound $\operatorname{Var}_\theta(\hat{\theta}) \ge \frac{1}{M F_Q(\rho_\theta)}$.

Let $\rho_\theta$ ($\theta \in I \subseteq \mathbb{R}$) be a $C^1$ family of density operators on a positive finite-dimensional Hilbert space $\mathcal{H}$ with SLD $L_\theta$ and $F_Q(\rho_\theta) > 0$. Let $\{E_x\}_{x \in X}$ be any finite POVM on $\mathcal{H}$ with outcome probabilities $p_\theta(x) = \operatorname{Tr}(E_x \rho_\theta)$, and define the *classical Fisher information* at $\theta$ by

$$
F_{\mathrm{cl}}\bigl(\{E_x\}; \rho_\theta\bigr) = \sum_{\substack{x \in X \\ p_\theta(x) > 0}} \frac{\bigl(\partial_\theta p_\theta(x)\bigr)^2}{p_\theta(x)}
$$

(note $\partial_\theta p_\theta(x) = 0$ automatically whenever $p_\theta(x) = 0$, since $p_t(x) \ge 0$ attains its minimum at $t = \theta$).

**(1) Braunstein–Caves Fisher-information bound.** (Braunstein–Caves 1994) For every finite POVM $\{E_x\}_{x \in X}$,

$$
F_{\mathrm{cl}}\bigl(\{E_x\}; \rho_\theta\bigr) \le F_Q(\rho_\theta).
$$

**(2) Quantum Cramér–Rao inequality.** For every integer $M \ge 1$, every POVM $\{E_y\}$ on $\mathcal{H}^{\otimes M}$ (even allowing collective entangled measurements across all $M$ copies), and every real-valued estimator $\hat{\theta}(y)$ that is locally unbiased at $\theta$ ($\mathbb{E}_\theta[\hat{\theta}] = \theta$ and $\partial_\theta \mathbb{E}_\theta[\hat{\theta}] = 1$),

$$
\operatorname{Var}_\theta(\hat{\theta}) \ge \frac{1}{M\, F_Q(\rho_\theta)}.
$$

## Proof sketch

For each outcome $x$ with $p_\theta(x) > 0$, $\partial_\theta p_\theta(x) = \operatorname{Tr}(E_x \partial_\theta \rho_\theta) = \operatorname{Re}\operatorname{Tr}(E_x \rho_\theta L_\theta)$. Applying Cauchy–Schwarz to the Hilbert–Schmidt inner product $\langle \sqrt{\rho_\theta}\sqrt{E_x},\, \sqrt{\rho_\theta} L_\theta \sqrt{E_x} \rangle = \operatorname{Tr}(\sqrt{E_x}\rho_\theta L_\theta \sqrt{E_x}) = \operatorname{Tr}(E_x \rho_\theta L_\theta)$ gives

$$
\frac{\bigl(\partial_\theta p_\theta(x)\bigr)^2}{p_\theta(x)} \le \frac{\bigl|\operatorname{Tr}(E_x \rho_\theta L_\theta)\bigr|^2}{\operatorname{Tr}(E_x \rho_\theta)} \le \operatorname{Tr}\bigl(\sqrt{E_x} L_\theta \rho_\theta L_\theta \sqrt{E_x}\bigr) = \operatorname{Tr}\bigl(E_x L_\theta \rho_\theta L_\theta\bigr).
$$

Summing over all $x \in X$ with $p_\theta(x) > 0$ and using $\sum_x E_x = I$ yields $F_{\mathrm{cl}}(\{E_x\}; \rho_\theta) \le \operatorname{Tr}(\rho_\theta L_\theta^2) = F_Q(\rho_\theta)$. Applying the classical Cramér–Rao bound to the POVM outcome law on $\rho_\theta^{\otimes M}$ together with additivity $F_Q(\rho_\theta^{\otimes M}) = M F_Q(\rho_\theta)$ yields (2).

## Depends on

- [Symmetric logarithmic derivative and quantum Fisher information](symmetric-logarithmic-derivative-and-quantum-fisher-information.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)
- [Cramér–Rao inequality](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Proof depends on

- [Convexity, additivity and purification bound for quantum Fisher information](convexity-and-additivity-of-quantum-fisher-information.md)
- [Cramér–Rao inequality](../../../Probability/statistical-estimation/fisher-information-and-the-cram-r-rao-bound/cramer-rao.md)

## Sources

- S. L. Braunstein and C. M. Caves, *Statistical distance and the geometry of quantum states*, Phys. Rev. Lett. 72 (1994), 3439–3443, equations (7)–(13). <https://doi.org/10.1103/PhysRevLett.72.3439>
- C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, 1976, Chapter VIII, Section 4.
