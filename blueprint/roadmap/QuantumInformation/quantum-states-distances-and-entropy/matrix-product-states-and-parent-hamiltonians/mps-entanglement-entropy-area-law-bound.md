# Entanglement-entropy area law for matrix product states

Every normalized open-boundary MPS of maximum bond dimension $D \ge 1$ has Schmidt rank at most $D$ and von Neumann entanglement entropy $S(\rho_A) \le \log_2 D$ across any contiguous cut; every periodic-boundary MPS of bond dimension $D$ has Schmidt rank at most $D^2$ and $S(\rho_A) \le 2\log_2 D$ across any contiguous block.

Let $|\psi\rangle \in (\mathbb{C}^d)^{\otimes N}$ ($N \ge 2$, $d \ge 2$) be a unit vector admitting an MPS representation of bond dimension at most $D \ge 1$, and let $A \subset \{1, \dots, N\}$ be a nonempty proper contiguous interval with reduced density operator $\rho_A = \operatorname{Tr}_{A^c}(|\psi\rangle\langle\psi|)$.

**(1) Open boundary conditions.** If $|\psi\rangle$ is an open-boundary MPS of bond dimension at most $D$ and $A = \{1, \dots, k\}$ ($1 \le k \le N - 1$), then $\operatorname{rank}(\rho_A) \le D$ and

$$
S(\rho_A) \le \log_2 D.
$$

**(2) Periodic boundary conditions or interior block.** If $|\psi\rangle$ is a periodic-boundary MPS of bond dimension $D$ (or an open-boundary MPS with an interior contiguous block $A = \{k_1, \dots, k_2\}$ having two boundary cuts), then $\operatorname{rank}(\rho_A) \le D^2$ and

$$
S(\rho_A) \le 2\log_2 D.
$$

More generally, across any bipartition $A | A^c$ whose boundary crosses $b \ge 1$ bonds of the MPS chain, $\operatorname{rank}(\rho_A) \le D^b$ and $S(\rho_A) \le b\log_2 D$.

## Proof sketch

Cutting a single bond $\alpha \in \{1, \dots, D\}$ in an open-boundary MPS writes $|\psi\rangle = \sum_{\alpha=1}^D |L_\alpha\rangle_A \otimes |R_\alpha\rangle_{A^c}$, exhibiting $|\psi\rangle$ as a sum of at most $D$ product terms. Hence the Schmidt rank $\operatorname{rank}(\rho_A)$ is at most $D$. By the maximum-entropy bound $S(\rho) \le \log_2 \operatorname{rank}(\rho)$, $S(\rho_A) \le \log_2 D$. Cutting $b$ bonds sums over $D^b$ boundary index tuples $(\alpha_1, \dots, \alpha_b)$, yielding $\operatorname{rank}(\rho_A) \le D^b$ and $S(\rho_A) \le b\log_2 D$ ($b = 2$ for a contiguous block on a ring).

## Depends on

- [Matrix product state (MPS) and bond dimension](matrix-product-state-and-bond-dimension.md)
- [Von Neumann entropy and Holevo information](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-and-holevo-information.md)

## Proof depends on

- [Schmidt decomposition](../../quantum-foundations/schmidt-decomposition.md)
- [Basic properties of von Neumann entropy: bounds, additivity, subadditivity and Araki-Lieb](../../quantum-shannon-theory/classical-quantum-information/von-neumann-entropy-properties.md)

## Sources

- D. Perez-Garcia, F. Verstraete, M. M. Wolf and J. I. Cirac, *Matrix product state representations*, Quantum Inf. Comput. 7 (2007), 401–430, Section 2. <https://doi.org/10.26421/QIC7.5-6-1>
- J. I. Cirac, D. Perez-Garcia, N. Schuch and F. Verstraete, *Matrix product states and projected entangled pair states: concepts, symmetries, theorems*, Rev. Mod. Phys. 93 (2021), 045003, Section II.B. <https://doi.org/10.1103/RevModPhys.93.045003>
