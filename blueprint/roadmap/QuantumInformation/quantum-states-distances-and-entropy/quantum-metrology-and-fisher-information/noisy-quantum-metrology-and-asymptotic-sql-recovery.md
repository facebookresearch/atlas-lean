# Channel-extension bound on quantum Fisher information

For $N$ parallel uses of a noisy channel $\Lambda_\theta$, with any probe state and ancilla, $F_Q \le 4\inf (N\|\alpha_{\tilde{K}}\| + N(N-1)\|\beta_{\tilde{K}}\|^2)$ over equivalent Kraus representations.

Let $\Lambda_\theta(\rho) = \sum_{j=1}^{r} K_j(\theta)\,\rho\, K_j(\theta)^\dagger$ ($\theta \in I \subseteq \mathbb{R}$) be a $C^1$ single-probe parameter-dependent quantum channel on a finite-dimensional Hilbert space $\mathcal{H}$, and consider $N \ge 1$ parallel uses $\Lambda_\theta^{\otimes N}$ applied to an arbitrary (possibly entangled, ancilla-assisted) probe state $\rho$ on $\mathcal{H}^{\otimes N} \otimes \mathcal{H}_A$.

(Escher–de Matos Filho–Davidovich 2011; Demkowicz-Dobrzański–Kołodyński–Guţă 2012, Eqs. (10)–(11)) For every equivalent smooth Kraus representation $\tilde{K}_j(\theta) = \sum_{k=1}^{r} u_{jk}(\theta) K_k(\theta)$ with smooth unitary gauge $u(\theta) \in U(r)$ (equivalently $\dot{\tilde{K}}_j = \dot{K}_j - i\sum_k h_{jk} K_k$ for Hermitian $h \in M_r(\mathbb{C})$ at $\theta$), define the Hermitian operators $\alpha_{\tilde{K}} = \sum_j \dot{\tilde{K}}_j^\dagger \dot{\tilde{K}}_j$ and $\beta_{\tilde{K}} = i\sum_j \dot{\tilde{K}}_j^\dagger \tilde{K}_j$. Then for every $N \ge 1$ and every probe state $\rho$,

$$
F_Q\bigl((\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(\rho)\bigr) \le 4 \inf_{h = h^\dagger} \left( N\,\|\alpha_{\tilde{K}}\| + N(N - 1)\,\|\beta_{\tilde{K}}\|^2 \right).
$$

## Proof sketch

Every smooth Kraus representation $\{\tilde{K}_j(\theta)\}$ defines a Stinespring purification $|\Psi_\theta\rangle = \sum_{\mathbf{j}} (\tilde{K}_{j_1}(\theta) \otimes \cdots \otimes \tilde{K}_{j_N}(\theta) \otimes I_A)|\psi\rangle \otimes |\mathbf{j}\rangle_E$ of $(\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(|\psi\rangle\langle\psi|)$. By data-processing monotonicity of QFI under tracing out $E$, $F_Q((\Lambda_\theta^{\otimes N} \otimes \mathrm{id}_A)(\rho)) \le 4\langle \dot{\Psi}_\theta | \dot{\Psi}_\theta \rangle$. Expanding $\langle \dot{\Psi}_\theta | \dot{\Psi}_\theta \rangle$ over single-site and two-site derivative pairs yields $N\langle \alpha_{\tilde{K}} \rangle + N(N-1)\langle \beta_{\tilde{K}}^{(1)}\beta_{\tilde{K}}^{(2)} \rangle \le N\|\alpha_{\tilde{K}}\| + N(N-1)\|\beta_{\tilde{K}}\|^2$.

## Depends on

- [Heisenberg limit and GHZ-state saturation for unitary phase estimation](heisenberg-limit-and-ghz-saturation.md)
- [Data-processing monotonicity of quantum Fisher information](data-processing-monotonicity-of-quantum-fisher-information.md)

## Proof depends on

- [Data-processing monotonicity of quantum Fisher information](data-processing-monotonicity-of-quantum-fisher-information.md)
- [Data-processing monotonicity of quantum Fisher information](data-processing-monotonicity-of-quantum-fisher-information.md)

## Sources

- B. M. Escher, R. L. de Matos Filho and L. Davidovich, *General framework for estimating the ultimate precision limit in noisy quantum-enhanced metrology*, Nature Physics 7 (2011), 406–411, equations (7)–(13). <https://doi.org/10.1038/nphys1958>
- R. Demkowicz-Dobrzański, J. Kołodyński and M. Guţă, *The elusive Heisenberg limit in quantum-enhanced metrology*, Nature Commun. 3 (2012), 1063, Channel extension section, Eqs. (10)–(11). <https://doi.org/10.1038/ncomms2067>
