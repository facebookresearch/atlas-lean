# Noisy quantum metrology and asymptotic restoration of 1/sqrt(N) scaling

Under $N$ parallel uses of a noisy channel $\Lambda_\theta(\rho) = \sum_j K_j(\theta)\rho K_j(\theta)^\dagger$ admitting a Kraus gauge with $\beta_{\tilde{K}} = 0$ (such as qubit dephasing or depolarizing noise), every $N$-probe state obeys $F_Q(\Lambda_\theta^{\otimes N}(\rho)) \le 4N\|\alpha_{\tilde{K}}\|$, restoring $O(1/\sqrt{N})$ precision scaling.

Let $\Lambda_\theta(\rho) = \sum_{j=1}^{r} K_j(\theta)\,\rho\, K_j(\theta)^\dagger$ ($\theta \in I \subseteq \mathbb{R}$) be a $C^1$ single-probe parameter-dependent quantum channel on a finite-dimensional Hilbert space $\mathcal{H}$, and consider $N \ge 1$ parallel uses $\Lambda_\theta^{\otimes N}$ applied to an arbitrary (possibly entangled, ancilla-assisted) probe state $\rho$ on $\mathcal{H}^{\otimes N} \otimes \mathcal{H}_A$.

**(1) Channel-extension QFI upper bound.** (Escher–de Matos Filho–Davidovich 2011; Demkowicz-Dobrzański–Kołodyński–Guţă 2012, Theorem 1) For every equivalent smooth Kraus representation $\tilde{K}_j(\theta) = \sum_{k=1}^{r} u_{jk}(\theta) K_k(\theta)$ with smooth unitary gauge $u(\theta) \in U(r)$ (equivalently $\dot{\tilde{K}}_j = \dot{K}_j - i\sum_k h_{jk} K_k$ for Hermitian $h \in M_r(\mathbb{C})$ at $\theta$), define the Hermitian operators $\alpha_{\tilde{K}} = \sum_j \dot{\tilde{K}}_j^\dagger \dot{\tilde{K}}_j$ and $\beta_{\tilde{K}} = i\sum_j \dot{\tilde{K}}_j^\dagger \tilde{K}_j$. Then for every $N \ge 1$ and every probe state $\rho$,

$$
F_Q\bigl((\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(\rho)\bigr) \le 4 \inf_{h = h^\dagger} \left( N\,\|\alpha_{\tilde{K}}\| + N(N - 1)\,\|\beta_{\tilde{K}}\|^2 \right).
$$

**(2) Algebraic SQL-restoration condition.** (Demkowicz-Dobrzański–Kołodyński–Guţă 2012, Theorem 2) A Hermitian gauge $h$ achieves $\beta_{\tilde{K}} = 0$ if and only if the operator $i\sum_j \dot{K}_j^\dagger K_j$ lies in the complex linear span $\operatorname{span}_{\mathbb{C}}\{K_j^\dagger K_k\}_{j,k=1}^{r}$ (equivalently, for unitary encoding followed by a $\theta$-independent channel $K_j(\theta) = K_j e^{-i\theta G}$, the generator $G$ satisfies $G \in \operatorname{span}_{\mathbb{C}}\{K_j^\dagger K_k\}$, the "Hamiltonian-in-Kraus-span" condition). Whenever such a gauge exists, the $N^2$ term vanishes identically and

$$
F_Q\bigl((\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(\rho)\bigr) \le 4 N\,\|\alpha_{\tilde{K}}\|, \qquad \text{hence } \Delta\theta \ge \frac{1}{2\sqrt{N\,\|\alpha_{\tilde{K}}\|}} \quad (\text{when }\|\alpha_{\tilde{K}}\| > 0).
$$

In particular, for qubit phase encoding $e^{-i\theta Z/2}$ followed by independent dephasing with visibility $\eta \in (0, 1)$ ($\rho \mapsto \frac{1+\eta}{2}\rho + \frac{1-\eta}{2} Z\rho Z$), $Z \in \operatorname{span}\{I, Z\} = \operatorname{span}\{K_j^\dagger K_k\}$ and $F_Q(\Lambda_\theta^{\otimes N}(\rho)) \le N\,\frac{\eta^2}{1 - \eta^2}$, ruling out Heisenberg $1/N$ scaling for every fixed $\eta < 1$; the same holds for qubit depolarizing noise with $p \in (0, 1)$ since $\operatorname{span}\{K_j^\dagger K_k\} = M_2(\mathbb{C})$.

## Proof sketch

Every smooth Kraus representation $\{\tilde{K}_j(\theta)\}$ defines a Stinespring purification $|\Psi_\theta\rangle = \sum_{\mathbf{j}} (\tilde{K}_{j_1}(\theta) \otimes \cdots \otimes \tilde{K}_{j_N}(\theta) \otimes I_A)|\psi\rangle \otimes |\mathbf{j}\rangle_E$ of $(\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(|\psi\rangle\langle\psi|)$. By data-processing monotonicity of QFI under tracing out $E$, $F_Q((\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(\rho)) \le 4\langle \dot{\Psi}_\theta | \dot{\Psi}_\theta \rangle$. Expanding $\langle \dot{\Psi}_\theta | \dot{\Psi}_\theta \rangle$ over single-site and two-site derivative pairs yields $N\langle \alpha_{\tilde{K}} \rangle + N(N-1)\langle \beta_{\tilde{K}}^{(1)}\beta_{\tilde{K}}^{(2)} \rangle \le N\|\alpha_{\tilde{K}}\| + N(N-1)\|\beta_{\tilde{K}}\|^2$. Since $\beta_{\tilde{K}} = i\sum_j \dot{K}_j^\dagger K_j + \sum_{j,k} h_{jk} K_k^\dagger K_j$, setting $\beta_{\tilde{K}} = 0$ is equivalent to $i\sum_j \dot{K}_j^\dagger K_j \in \operatorname{span}\{K_k^\dagger K_j\}$. For qubit dephasing with $K_0 = \sqrt{(1+\eta)/2}\,e^{-i\theta Z/2}$ and $K_1 = \sqrt{(1-\eta)/2}\,Z e^{-i\theta Z/2}$, choosing $h = -\frac{1}{2\sqrt{1-\eta^2}} X$ gives $\beta_{\tilde{K}} = 0$ and $\|\alpha_{\tilde{K}}\| = \frac{\eta^2}{4(1-\eta^2)}$, yielding $4N\|\alpha_{\tilde{K}}\| = N\eta^2/(1-\eta^2)$.

## Depends on

- [Heisenberg limit and GHZ-state saturation for unitary phase estimation](heisenberg-limit-and-ghz-saturation.md)
- [Data-processing monotonicity of quantum Fisher information](data-processing-monotonicity-of-quantum-fisher-information.md)

## Proof depends on

- [Convexity, additivity and purification bound for quantum Fisher information](convexity-and-additivity-of-quantum-fisher-information.md)
- [Data-processing monotonicity of quantum Fisher information](data-processing-monotonicity-of-quantum-fisher-information.md)

## Sources

- B. M. Escher, R. L. de Matos Filho and L. Davidovich, *General framework for estimating the ultimate precision limit in noisy quantum-enhanced metrology*, Nature Physics 7 (2011), 406–411, equations (7)–(13). <https://doi.org/10.1038/nphys1958>
- R. Demkowicz-Dobrzański, J. Kołodyński and M. Guţă, *The elusive Heisenberg limit in quantum-enhanced metrology*, Nature Commun. 3 (2012), 1063, Theorems 1 and 2. <https://doi.org/10.1038/ncomms2067>
