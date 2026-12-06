# Heisenberg limit and GHZ-state saturation for unitary phase estimation

Under $N$-probe unitary encoding $e^{-i\theta \sum_{k=1}^N h_k}$, every probe state satisfies $F_Q(\rho_\theta) \le N^2(\Delta h)^2$, giving the Heisenberg limit $\Delta\theta \ge \frac{1}{N\,\Delta h}$, which is saturated by the GHZ state $\frac{1}{\sqrt{2}}(|\lambda_{\max}\rangle^{\otimes N} + |\lambda_{\min}\rangle^{\otimes N})$.

Let $h$ be a non-scalar Hermitian operator on a finite-dimensional Hilbert space $\mathcal{H}$ ($\dim \mathcal{H} \ge 2$) with spectral width $\Delta h = \lambda_{\max} - \lambda_{\min} > 0$, let $H_N = \sum_{k=1}^{N} h^{(k)}$ on $\mathcal{H}^{\otimes N}$ ($N \ge 1$), and allow an arbitrary finite-dimensional ancilla space $\mathcal{H}_A$ untouched by the encoding ($U_\theta^{\otimes N} \otimes I_A$).

**(1) Heisenberg upper bound on QFI.** (Giovannetti–Lloyd–Maccone 2006) Since $\lambda_{\max}(H_N \otimes I_A) - \lambda_{\min}(H_N \otimes I_A) = N\,\Delta h$, every (possibly entangled, ancilla-assisted, mixed) probe state $\rho$ on $\mathcal{H}^{\otimes N} \otimes \mathcal{H}_A$ satisfies

$$
F_Q\bigl((U_\theta^{\otimes N} \otimes I_A)\,\rho\,((U_\theta^\dagger)^{\otimes N} \otimes I_A)\bigr) \le N^2\,(\Delta h)^2,
$$

and therefore every locally unbiased estimator obeys the *Heisenberg limit*

$$
\Delta\theta \ge \frac{1}{N\,\Delta h},
$$

a quadratic $\sqrt{N}$ enhancement over the standard quantum limit $1/(\sqrt{N}\,\Delta h)$. The identical bound $F_Q \le N^2(\Delta h)^2$ also holds for arbitrary adaptive sequential circuits making $N$ uses of $U_\theta$ interleaved with $\theta$-independent unitaries.

**(2) GHZ-state saturation.** The maximally entangled $N$-probe *GHZ state*

$$
|\mathrm{GHZ}_N\rangle = \frac{1}{\sqrt{2}}\bigl(|\lambda_{\max}\rangle^{\otimes N} + |\lambda_{\min}\rangle^{\otimes N}\bigr)
$$

evolves to $\frac{1}{\sqrt{2}}(e^{-i N \lambda_{\max} \theta}|\lambda_{\max}\rangle^{\otimes N} + e^{-i N \lambda_{\min} \theta}|\lambda_{\min}\rangle^{\otimes N})$, achieves exact variance $\operatorname{Var}_{|\mathrm{GHZ}_N\rangle}(H_N) = \frac{1}{4} N^2 (\Delta h)^2$, hence $F_Q = N^2 (\Delta h)^2$, and attains $F_{\mathrm{cl}} = N^2(\Delta h)^2$ at any $\theta$ with $\sin(N\Delta h\,\theta) \neq 0$ by measuring the two-outcome projector onto $|\mathrm{GHZ}_N^\pm\rangle = \frac{1}{\sqrt{2}}(|\lambda_{\max}\rangle^{\otimes N} \pm |\lambda_{\min}\rangle^{\otimes N})$ (which can be implemented by local measurements in the $\{|\lambda_{\max}\rangle \pm |\lambda_{\min}\rangle\}$ basis on the two-dimensional code subspace $\operatorname{span}\{|\lambda_{\max}\rangle, |\lambda_{\min}\rangle\}^{\otimes N}$ followed by classical parity).

## Proof sketch

Convexity of QFI reduces the maximum over mixed states to pure states $|\Psi\rangle \in \mathcal{H}^{\otimes N} \otimes \mathcal{H}_A$, where $F_Q = 4\operatorname{Var}_{|\Psi\rangle}(H_N \otimes I_A)$. Since the extreme eigenvalues of $H_N \otimes I_A$ are $N \lambda_{\max}$ and $N \lambda_{\min}$, Popoviciu's inequality gives $4\operatorname{Var}(H_N \otimes I_A) \le N^2 (\Delta h)^2$, with equality on $|\mathrm{GHZ}_N\rangle$. For adaptive sequential circuits $W_\theta = V_N U_\theta \cdots V_1 U_\theta$, shifting the generator by a global phase to $\tilde{h} = h - \frac{\lambda_{\max} + \lambda_{\min}}{2} I$ preserves the output density matrix while giving $\|\tilde{h}\| = \Delta h / 2$; differentiating $W_\theta|\psi\rangle$ and applying the triangle inequality gives $\||\partial_\theta W_\theta|\psi\rangle\| \le N \|\tilde{h}\| = N\Delta h / 2$, whence $F_Q \le 4\||\partial_\theta W_\theta|\psi\rangle\|^2 \le N^2 (\Delta h)^2$.

## Depends on

- [Standard quantum limit (SQL) for separable probe states](standard-quantum-limit-for-separable-probes.md)
- [Attainability of the single-parameter quantum Cramér–Rao bound via SLD eigenbasis](attainability-of-single-parameter-quantum-cramer-rao-bound.md)
- [Bell basis and maximally entangled states](../../quantum-foundations/bell-basis-and-maximally-entangled-states.md)

## Proof depends on

- [Standard quantum limit (SQL) for separable probe states](standard-quantum-limit-for-separable-probes.md)
- [Convexity, additivity and purification bound for quantum Fisher information](convexity-and-additivity-of-quantum-fisher-information.md)

## Sources

- V. Giovannetti, S. Lloyd and L. Maccone, *Quantum metrology*, Phys. Rev. Lett. 96 (2006), 010401, equations (7)–(16). <https://doi.org/10.1103/PhysRevLett.96.010401>
- V. Giovannetti, S. Lloyd and L. Maccone, *Advances in quantum metrology*, Nature Photonics 5 (2011), 222–229, Section 2. <https://doi.org/10.1038/nphoton.2011.35>
