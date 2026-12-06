# MPS transfer operator and exponential decay of correlations

For a translation-invariant MPS, the transfer operator $\mathbb{E}(X) = \sum_i A^{[i]} X (A^{[i]})^\dagger$ is completely positive; when $1$ is its unique simple peripheral eigenvalue with positive fixed points and gap $1 - |\lambda_2| > 0$, connected correlations decay with length $\xi = -1/\ln|\lambda_2|$.

Let $\{A^{[i]}\}_{i=1}^{d} \subset M_D(\mathbb{C})$ ($d \ge 2$, $D \ge 1$) define a translation-invariant periodic-boundary MPS $|\psi_N\rangle = \sum_{i_1,\dots,i_N} \operatorname{Tr}(A^{[i_1]}\cdots A^{[i_N]}) |i_1\cdots i_N\rangle$. Define the *MPS transfer operator* $\mathbb{E} : M_D(\mathbb{C}) \to M_D(\mathbb{C})$ and the *local-operator transfer map* $\mathbb{E}_O$ (for any single-site observable $O \in M_d(\mathbb{C})$) by

$$
\mathbb{E}(X) = \sum_{i=1}^{d} A^{[i]} X \bigl(A^{[i]}\bigr)^\dagger, \qquad \mathbb{E}_O(X) = \sum_{i, j = 1}^{d} O_{ij}\, A^{[j]} X \bigl(A^{[i]}\bigr)^\dagger.
$$

Suppose $\mathbb{E}$ is in right-canonical normal form: $\mathbb{E}(I_D) = I_D$, there exists a strictly positive density matrix $\Lambda > 0$ ($\operatorname{Tr}(\Lambda) = 1$) with $\mathbb{E}^*(\Lambda) = \Lambda$, and $1$ is a simple (unique peripheral) eigenvalue of $\mathbb{E}$, meaning every other eigenvalue $\lambda$ of $\mathbb{E}$ satisfies $|\lambda| \le |\lambda_2| < 1$.

(Fannes–Nachtergaele–Werner 1992; Perez-Garcia et al. 2007)

**(1) Norm convergence.** As $N \to \infty$, $\langle \psi_N | \psi_N \rangle = \operatorname{Tr}(\mathbb{E}^N) = 1 + O(N^{D^2} |\lambda_2|^N) \to 1$.

**(2) Exponential correlation decay.** For any two single-site observables $O_1, O_2 \in M_d(\mathbb{C})$ at separation $r \ge 1$, the thermodynamic-limit connected two-point correlation satisfies

$$
\lim_{N \to \infty} \left(\frac{\langle \psi_N | O_1^{(1)} O_2^{(r+1)} | \psi_N \rangle}{\langle \psi_N | \psi_N \rangle} - \frac{\langle \psi_N | O_1^{(1)} | \psi_N \rangle \langle \psi_N | O_2^{(r+1)} | \psi_N \rangle}{\langle \psi_N | \psi_N \rangle^2}\right) = \operatorname{Tr}\!\Bigl(\Lambda\, \mathbb{E}_{O_1}\bigl((\mathbb{E}^{r-1} - \mathbb{P}_1)(\mathbb{E}_{O_2}(I_D))\bigr)\Bigr),
$$

where $\mathbb{P}_1(X) = \operatorname{Tr}(\Lambda X)\, I_D$ is the rank-one spectral projector onto eigenvalue $1$. Consequently, whenever $0 < |\lambda_2| < 1$, connected correlations decay exponentially at rate governed by the *correlation length* $\xi = -1/\ln|\lambda_2|$ (and vanish identically for $r \ge D^2$ if $\lambda_2 = 0$).

## Proof sketch

Expanding the trace inner product yields $\langle \psi_N | O_1^{(1)} O_2^{(r+1)} | \psi_N \rangle = \operatorname{Tr}(\mathbb{E}_{O_1} \mathbb{E}^{r-1} \mathbb{E}_{O_2} \mathbb{E}^{N - r - 1})$ (viewing $\mathbb{E}$ as a $D^2 \times D^2$ linear operator on $M_D(\mathbb{C})$). Because $1$ is the unique peripheral eigenvalue of $\mathbb{E}$ and is simple with right eigenvector $I_D$ and left eigenvector $\Lambda$, $\mathbb{E}^m = \mathbb{P}_1 + (\mathbb{E} - \mathbb{P}_1)^m$ where the spectral radius of $\mathbb{E} - \mathbb{P}_1$ is $|\lambda_2| < 1$. Letting $N \to \infty$ replaces $\mathbb{E}^{N-r-1}$ by $\mathbb{P}_1$ and subtracts the disconnected product $\operatorname{Tr}(\Lambda \mathbb{E}_{O_1}(I_D))\operatorname{Tr}(\Lambda \mathbb{E}_{O_2}(I_D)) = \operatorname{Tr}(\Lambda \mathbb{E}_{O_1}(\mathbb{P}_1(\mathbb{E}_{O_2}(I_D))))$, leaving $(\mathbb{E} - \mathbb{P}_1)^{r-1}$ of norm $O(r^{D^2} |\lambda_2|^{r-1})$.

## Depends on

- [Matrix product state (MPS) and bond dimension](matrix-product-state-and-bond-dimension.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Proof depends on

- [Matrix product state (MPS) and bond dimension](matrix-product-state-and-bond-dimension.md)

## Sources

- M. Fannes, B. Nachtergaele and R. F. Werner, *Finitely correlated states on quantum spin chains*, Commun. Math. Phys. 144 (1992), 443–490, Section 2. <https://doi.org/10.1007/BF02099178>
- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Section 3. <https://doi.org/10.26421/QIC7.5-6-1>
