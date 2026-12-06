# Fundamental theorem of matrix product states

Two injective translation-invariant MPS tensors $\{A^{[i]}\}$ and $\{B^{[i]}\}$ in canonical form generate the same state $|\psi_N(A)\rangle \propto |\psi_N(B)\rangle$ for all sufficiently large system sizes $N$ if and only if they have the same bond dimension $D$ and are related by a unique (up to phase) unitary similarity $B^{[i]} = e^{i\theta} U A^{[i]} U^\dagger$.

Let $\{A^{[i]}\}_{i=1}^{d} \subset M_{D_A}(\mathbb{C})$ and $\{B^{[i]}\}_{i=1}^{d} \subset M_{D_B}(\mathbb{C})$ ($d \ge 2$, $D_A, D_B \ge 1$) be injective translation-invariant MPS tensors in right-canonical form (each with $\sum_i A^{[i]}(A^{[i]})^\dagger = I_{D_A}$, $\sum_i B^{[i]}(B^{[i]})^\dagger = I_{D_B}$, and strictly positive left fixed-point density matrices $\Lambda_A, \Lambda_B$).

(Perez-Garcia–Verstraete–Wolf–Cirac 2007, Theorem 4; Cirac–Perez-Garcia–Schuch–Verstraete 2021, Theorem II.4) The periodic-boundary states $|\psi_N(A)\rangle$ and $|\psi_N(B)\rangle$ are proportional (define the same physical state) for all sufficiently large $N$ (in fact, for a single system size $N \ge 2L + 1$ where $L = \max(L_A, L_B)$ is the maximum injectivity length) if and only if $D_A = D_B = D$ and there exist a phase $e^{i\theta} \in U(1)$ and a unitary matrix $U \in U(D)$ such that

$$
B^{[i]} = e^{i\theta}\, U A^{[i]} U^\dagger \qquad \text{for all } i \in \{1, \dots, d\}.
$$

Moreover, $U$ is unique up to a scalar phase. Consequently, any global on-site symmetry $u^{\otimes N} |\psi_N(A)\rangle = e^{i\phi_N} |\psi_N(A)\rangle$ ($u \in U(d)$) acts on the virtual bond space by a projective unitary representation $V_u$ satisfying $\sum_j u_{ij} A^{[j]} = e^{i\theta_u} V_u A^{[i]} V_u^\dagger$, classifying 1D symmetry-protected topological (SPT) phases via $H^2(G, U(1))$.

## Proof sketch

If $B^{[i]} = e^{i\theta} U A^{[i]} U^\dagger$, cyclicity of the trace gives $|\psi_N(B)\rangle = e^{iN\theta}|\psi_N(A)\rangle$. Conversely, consider the mixed transfer operator $\mathbb{E}_{A,B}(X) = \sum_{i=1}^d A^{[i]} X (B^{[i]})^\dagger$. By Cauchy–Schwarz applied to the Kraus maps $\mathbb{E}_A$ and $\mathbb{E}_B$, the spectral radius of $\mathbb{E}_{A,B}$ is at most $1$, with equality achieved (by $|\langle \psi_N(B) | \psi_N(A) \rangle| / (\|\psi_N(A)\|\|\psi_N(B)\|) = 1$) if and only if there exists a nonzero matrix $V$ satisfying $\mathbb{E}_{A,B}(V) = e^{-i\theta} V$. Right-canonical normalization and strict positivity of $\Lambda_A, \Lambda_B$ force $V^\dagger V = c I_{D_B}$ and $V V^\dagger = c I_{D_A}$ (so $D_A = D_B$ and $U = V/\sqrt{c}$ is unitary) together with the equality condition $A^{[i]} U = e^{-i\theta} U B^{[i]}$ for every $i$.

## Depends on

- [Injective MPS and the quantum Wielandt inequality](injective-mps-and-quantum-wielandt-bound.md)
- [Canonical form and Schmidt spectrum of matrix product states](canonical-form-and-schmidt-spectrum-of-mps.md)

## Proof depends on

- [Injective MPS and the quantum Wielandt inequality](injective-mps-and-quantum-wielandt-bound.md)
- [MPS transfer operator and exponential decay of correlations](mps-transfer-operator-and-exponential-correlation-decay.md)

## Sources

- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Theorem 4. <https://doi.org/10.26421/QIC7.5-6-1>
- J. I. Cirac, D. Perez-Garcia, N. Schuch and F. Verstraete, *Matrix product states and projected entangled pair states: concepts, symmetries, theorems*, Rev. Mod. Phys. 93 (2021), 045003, Section II.D, Theorem II.4. <https://doi.org/10.1103/RevModPhys.93.045003>
