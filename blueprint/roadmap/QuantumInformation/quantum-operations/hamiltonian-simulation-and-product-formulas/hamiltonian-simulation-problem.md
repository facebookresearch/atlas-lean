# Finite-dimensional Hamiltonian simulation problem and query models

Given a finite-dimensional Hermitian Hamiltonian $H = \sum_{\gamma=1}^\Gamma H_\gamma$ (or sparse oracle access to $H$), evolution time $t \in \mathbb{R}$, and accuracy $\varepsilon \in (0, 1)$, Hamiltonian simulation seeks a unitary circuit $V$ (or block-encoding) satisfying $\|V - e^{-itH}\| \le \varepsilon$ (or half-diamond distance $\frac{1}{2}\|\mathcal{V} - \mathcal{U}_t\|_\diamond \le \varepsilon$).

Let $\mathcal{H}$ be a finite-dimensional complex Hilbert space of positive dimension $d \ge 1$ (typically $d = 2^n$ for $n \ge 1$ qubits), let $H \in \mathcal{L}(\mathcal{H})$ be Hermitian, let $t \in \mathbb{R}$, and let $\varepsilon \in (0, 1)$.

**(1) Exact time-evolution target.** The target unitary is $U(t) = e^{-itH}$ (generating the unitary channel $\mathcal{U}_t(\rho) = U(t)\rho U(t)^\dagger$). A unitary $V$ on $\mathcal{H}$ (or on $\mathcal{H} \otimes \mathcal{H}_A$ acting on $\mathcal{H} \otimes |0^a\rangle$) *$\varepsilon$-simulates* $e^{-itH}$ in spectral norm if $\|(V - e^{-itH} \otimes I_A)(|\psi\rangle \otimes |0^a\rangle)\| \le \varepsilon$ for all unit $|\psi\rangle \in \mathcal{H}$.

**(2) Standard input access models.** (Lloyd 1996; Berry–Ahokas–Cleve–Sanders 2007; Low–Chuang 2019)
- *Sum of local / Pauli terms:* $H = \sum_{\gamma=1}^\Gamma H_\gamma$ with Hermitian summands $H_\gamma$ whose individual exponentials $e^{-i\tau H_\gamma}$ can be implemented directly (e.g., $\ell_1$-norm $\lambda = \sum_\gamma \|H_\gamma\|$).
- *Sparse matrix oracle:* $H$ is $s$-sparse (at most $s$ nonzero entries per row/column) with max-norm $\|H\|_{\max} = \max_{j,k} |H_{jk}|$, accessed via column-index and matrix-entry unitaries.
- *Block-encoding:* $H$ is embedded in the top-left block of a unitary $U$ with normalization factor $\alpha \ge \|H\|$, as $(\langle 0^a| \otimes I) U (|0^a\rangle \otimes I) = H/\alpha$.

Note that spectral-norm error $\|V - U(t)\| \le \varepsilon$ implies half-diamond-norm channel error $\frac{1}{2}\|\mathcal{V} - \mathcal{U}_t\|_\diamond \le \varepsilon$ (since $\frac{1}{2}\|V\rho V^\dagger - U\rho U^\dagger\|_1 \le \|V - U\|$ for every state $\rho$ on $\mathcal{H}_R \otimes \mathcal{H}$).

## Depends on

- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)
- [Block encoding](../../../ComputerScience/quantum-algorithms/shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/block-encodings-and-their-products/is-block-encoding.md)

## Proof depends on

- [Trace norm and trace distance](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Time evolution by a Hermitian Hamiltonian is unitary](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/unitary-time-evolution.md)

## Sources

- S. Lloyd, *Universal quantum simulators*, Science 273 (1996), 1073–1078. <https://doi.org/10.1126/science.273.5278.1073>
- D. W. Berry, G. Ahokas, R. Cleve and B. C. Sanders, *Efficient quantum algorithms for simulating sparse Hamiltonians*, Commun. Math. Phys. 270 (2007), 359–371, Section 2. <https://doi.org/10.1007/s00220-006-0150-x>
- G. H. Low and I. L. Chuang, *Hamiltonian simulation by qubitization*, Quantum 3 (2019), 163, Section 2. <https://doi.org/10.22331/q-2019-07-12-163>
